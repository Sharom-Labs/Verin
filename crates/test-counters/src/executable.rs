/// Brings every page of this executable's code and data into memory now, so
/// that no measured region pays for it later. Returns the pages touched.
///
/// The operating system loads an executable's pages lazily, on first touch.
/// On macOS the first process to run a freshly linked binary also verifies
/// each page against the code signature as it arrives (hashing it in the
/// kernel), about 100,000 instructions per 16 KiB page, all counted in this
/// process's retired instructions. Without this, the first test of the first
/// process after every build pays millions of extra instructions for code it
/// merely touched first. Later processes find the pages cached and verified,
/// so the call then costs one minor fault per page.
///
/// Elsewhere this does nothing and returns zero (Linux page-ins are not
/// counted yet: instructions are not read there).
pub fn load_executable_pages() -> usize {
    platform::load_executable_pages()
}

#[cfg(target_os = "macos")]
mod platform {
    use std::ffi::{c_char, c_ulong};

    /// The start of `struct mach_header_64` from `<mach-o/loader.h>`; only
    /// passed back to dyld, never read here.
    #[repr(C)]
    struct MachHeader {
        magic: u32,
    }

    // SAFETY: declared in `<mach-o/dyld.h>` and `<mach-o/getsect.h>` with these
    // signatures (on 64-bit macOS `getsegmentdata` takes a `mach_header_64 *`
    // and an `unsigned long *`); all live in libSystem, which every macOS
    // process links.
    unsafe extern "C" {
        fn _dyld_get_image_header(image_index: u32) -> *const MachHeader;
        fn getsegmentdata(
            header: *const MachHeader,
            segment_name: *const c_char,
            size: *mut c_ulong,
        ) -> *mut u8;
    }

    /// Segments mapped from the file and touched by running code. `__LINKEDIT`
    /// (symbol tables, read only for backtraces) is left out.
    const SEGMENTS: [&std::ffi::CStr; 3] = [c"__TEXT", c"__DATA_CONST", c"__DATA"];

    /// Smaller than or equal to every macOS page size, so every page is read.
    const STEP: usize = 4096;

    pub(super) fn load_executable_pages() -> usize {
        // SAFETY: image 0 is the main executable, loaded for the life of the
        // process; dyld returns null only for an index past the image count.
        let header = unsafe { _dyld_get_image_header(0) };
        if header.is_null() {
            return 0;
        }
        let mut pages = 0;
        for segment in SEGMENTS {
            let mut size: c_ulong = 0;
            // SAFETY: `header` is the loaded main executable's header, the name
            // is a NUL-terminated string, and `size` is a writable `c_ulong`.
            let start = unsafe { getsegmentdata(header, segment.as_ptr(), &mut size) };
            if start.is_null() {
                continue;
            }
            for offset in (0..size as usize).step_by(STEP) {
                let address = start.wrapping_add(offset);
                // SAFETY: dyld reports `[start, start + size)` as the segment
                // mapped (with the slide applied) and readable for the life of
                // the process, and `offset < size`. A volatile read of one byte
                // has no alignment requirement and cannot be optimized away.
                let _ = unsafe { std::ptr::read_volatile(address) };
                pages += 1;
            }
        }
        pages
    }
}

#[cfg(not(target_os = "macos"))]
mod platform {
    pub(super) fn load_executable_pages() -> usize {
        0
    }
}
