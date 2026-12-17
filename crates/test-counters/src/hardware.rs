/// Counters the operating system keeps for this whole process.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProcessCounters {
    /// Retired instructions, where hardware counters are readable without
    /// privileges (macOS on Apple Silicon). `None` elsewhere.
    pub instructions: Option<u64>,
    /// CPU cycles, where readable alongside instructions; instructions per
    /// cycle well below a workload's usual value means the core was shared
    /// or slowed (an efficiency core, preemption).
    pub cycles: Option<u64>,
    /// User plus system CPU time across all threads, in Mach absolute ticks.
    pub cpu_ticks: Option<u64>,
    /// Physical memory footprint in bytes, where available.
    pub footprint_bytes: Option<u64>,
}

/// Reads this process's counters.
///
/// Instruction counts are per process, so a measurement is clean only while
/// one test runs at a time in the process (the runner uses one test thread
/// per worker process).
pub fn process_counters() -> ProcessCounters {
    platform::process_counters()
}

#[cfg(target_os = "macos")]
mod platform {
    use super::ProcessCounters;

    const RUSAGE_INFO_V4: i32 = 4;

    /// `struct rusage_info_v4` from `<sys/resource.h>`, field for field.
    #[repr(C)]
    #[derive(Default)]
    struct RusageInfoV4 {
        uuid: [u8; 16],
        user_time: u64,
        system_time: u64,
        package_idle_wakeups: u64,
        interrupt_wakeups: u64,
        page_ins: u64,
        wired_size: u64,
        resident_size: u64,
        physical_footprint: u64,
        process_start_absolute_time: u64,
        process_exit_absolute_time: u64,
        child_user_time: u64,
        child_system_time: u64,
        child_package_idle_wakeups: u64,
        child_interrupt_wakeups: u64,
        child_page_ins: u64,
        child_elapsed_absolute_time: u64,
        disk_bytes_read: u64,
        disk_bytes_written: u64,
        cpu_time_quality_of_service: [u64; 7],
        billed_system_time: u64,
        serviced_system_time: u64,
        logical_writes: u64,
        lifetime_maximum_physical_footprint: u64,
        instructions: u64,
        cycles: u64,
        billed_energy: u64,
        serviced_energy: u64,
        interval_maximum_physical_footprint: u64,
        runnable_time: u64,
    }

    // SAFETY: `proc_pid_rusage` is declared in `<libproc.h>` with this
    // signature (`rusage_info_t *` is a pointer to the flavor's struct) and
    // lives in libSystem, which every macOS process links.
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut RusageInfoV4) -> i32;
    }

    pub(super) fn process_counters() -> ProcessCounters {
        let mut info = RusageInfoV4::default();
        let pid = std::process::id() as i32;
        // SAFETY: `info` is a live, writable `rusage_info_v4`, which is exactly
        // what the `RUSAGE_INFO_V4` flavor writes, and `pid` is our own process.
        let status = unsafe { proc_pid_rusage(pid, RUSAGE_INFO_V4, &mut info) };
        if status != 0 {
            return ProcessCounters::default();
        }
        ProcessCounters {
            // Intel Macs report zero instructions.
            instructions: (info.instructions != 0).then_some(info.instructions),
            cycles: (info.cycles != 0).then_some(info.cycles),
            footprint_bytes: Some(info.physical_footprint),
            cpu_ticks: Some(info.user_time.saturating_add(info.system_time)),
        }
    }
}

// Linux: perf counters (`perf_event_open`) are the intended source; not wired
// up yet. Until then other platforms report wall time only.
#[cfg(not(target_os = "macos"))]
mod platform {
    use super::ProcessCounters;

    pub(super) fn process_counters() -> ProcessCounters {
        ProcessCounters::default()
    }
}
