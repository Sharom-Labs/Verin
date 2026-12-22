use verin_c::*;

use crate::support::Session;

fn serialize(session: &Session, value: *const verin::Value) -> Vec<u8> {
    let mut bytes = std::ptr::null_mut();
    let mut length = 0;
    unsafe {
        assert_eq!(
            verin_value_serialize(session.ctx, value, &mut bytes, &mut length),
            OK,
            "{}",
            session.message()
        );
        let copy = std::slice::from_raw_parts(bytes, length).to_vec();
        verin_bytes_free(bytes);
        copy
    }
}

#[test]
fn values_round_trip_through_bytes_into_another_workspace() {
    Session::with_pair(|first, second| {
        let e = first.parse("sin(x)^2 + 3/4");
        unsafe {
            let items = [verin_value_new_expression(e), verin_value_new_integer(7)];
            let mut list = std::ptr::null_mut();
            let pointers = [items[0] as *const _, items[1] as *const _];
            assert_eq!(verin_value_new_list(pointers.as_ptr(), 2, &mut list), OK);
            let bytes = serialize(first, list);
            assert_eq!(&bytes[..8], b"\x89VERIN\r\n");
            assert_eq!(&bytes[8..12], b"VALU");
            assert_eq!(&bytes[12..16], &1u32.to_le_bytes());

            let mut read = std::ptr::null_mut();
            assert_eq!(
                verin_value_deserialize(second.ctx, bytes.as_ptr(), bytes.len(), &mut read),
                OK,
                "{}",
                second.message()
            );
            let mut copied = 0;
            assert_eq!(
                verin_value_expression(verin_value_list_item(read, 0), &mut copied),
                OK
            );
            assert_eq!(second.text(copied), first.text(e));
            // The same value gives the same bytes, in either workspace.
            assert_eq!(serialize(second, read), bytes);
            for value in [items[0], items[1], list, read] {
                verin_value_free(value);
            }
        }
    });
}

#[test]
fn other_bytes_are_refused() {
    let session = Session::new();
    let mut read = std::ptr::null_mut();
    unsafe {
        let garbage = b"not a Verin value at all";
        assert_eq!(
            verin_value_deserialize(session.ctx, garbage.as_ptr(), garbage.len(), &mut read),
            USAGE_ERROR
        );
        assert_eq!(session.kind(), 506);
        assert!(read.is_null());
        let value = verin_value_new_bool(true);
        let mut bytes = serialize(&session, value);
        verin_value_free(value);
        bytes.push(0);
        assert_eq!(
            verin_value_deserialize(session.ctx, bytes.as_ptr(), bytes.len(), &mut read),
            USAGE_ERROR,
            "trailing bytes"
        );
    }
}
