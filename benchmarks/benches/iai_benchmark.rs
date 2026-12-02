use const_sized_bit_set::prelude::*;
use iai_callgrind::{library_benchmark, library_benchmark_group, main};

use std::hint::black_box;

const FULL_SET: BitSetArray<4> = BitSetArray::ALL;
const EMPTY_SET: BitSetArray<4> = BitSetArray::EMPTY;

/// These numbers have been selected randomly, but of course they are the same every time
const RANDOM_SET: BitSetArray<4> = BitSetArray::from_inner_const([
    0b1001000101101011101011011011011010100110101011100001000100100001,
    0b0010101001000010100111111101001110100111101111000111100101010001,
    0b1110100110001111100101101001101001000110010010001111111011001001,
    0b0101010010001111000001000111000110111011111101010011101010111001,
]);
const HALF_EMPTY_SET: BitSetArray<4> = BitSetArray::from_inner_const(
    [0b101010101010101010101010101010101010101010101010101010101010101; 4],
);

/// Guaranteed to be random
const RANDOM_BITSET64: BitSet64 =
    BitSet64::from_inner_const(0b1001000101101011101011011011011010100110101011100001000100100001);

const FULL_BITSET64: BitSet64 = BitSet64::ALL;
const HALF_BITSET64: BitSet64 = BitSet64::from_inner_const(0b101010101010101010101010101010101010101010101010101010101010101);
const EMPTY_BITSET64: BitSet64 = BitSet64::EMPTY;

#[library_benchmark]
#[bench::full(FULL_BITSET64)]
#[bench::half(HALF_BITSET64)]
#[bench::empty(EMPTY_BITSET64)]
#[bench::random(RANDOM_BITSET64)]
fn bit_set_nth(set: BitSet64) -> u32 {
    let mut acc = 0;
    for n in 0..(BitSetArray::<4>::CAPACITY) {
        let index = black_box(set).nth(black_box(n)).unwrap_or_default();
        acc += index;
    }
    acc
}

#[library_benchmark]
#[bench::full(FULL_SET)]
#[bench::half(HALF_EMPTY_SET)]
#[bench::empty(EMPTY_SET)]
#[bench::random(RANDOM_SET)]
fn sum_all_elements_with_sum(set: BitSetArray<4>) -> u32 {
    black_box(set).iter().sum()
}

#[library_benchmark]
#[bench::full(FULL_SET)]
#[bench::half(HALF_EMPTY_SET)]
#[bench::empty(EMPTY_SET)]
#[bench::random(RANDOM_SET)]
fn sum_all_elements_next(set: BitSetArray<4>) -> u32 {
    let mut acc = 0u32;
    let binding = black_box(set);
    let iter = binding.iter();
    for x in iter {
        acc = acc.wrapping_add(x);
    }
    acc
}

#[library_benchmark]
#[bench::full(FULL_SET)]
#[bench::half(HALF_EMPTY_SET)]
#[bench::empty(EMPTY_SET)]
#[bench::random(RANDOM_SET)]
fn sum_all_elements_next_back(set: BitSetArray<4>) -> u32 {
    let mut acc = 0u32;
    let binding = black_box(set);
    let mut iter = binding.iter();
    while let Some(x) = iter.next_back() {
        acc = acc.wrapping_add(x);
    }
    acc
}

#[library_benchmark]
#[bench::full(FULL_SET)]
#[bench::half(HALF_EMPTY_SET)]
#[bench::empty(EMPTY_SET)]
#[bench::random(RANDOM_SET)]
fn sum_all_elements_fold(set: BitSetArray<4>) -> u32 {
    black_box(set).iter().fold(0, |acc, x| acc.wrapping_add(x))
}

#[library_benchmark]
#[bench::full(FULL_SET)]
#[bench::half(HALF_EMPTY_SET)]
#[bench::empty(EMPTY_SET)]
#[bench::random(RANDOM_SET)]
fn sum_all_elements_rfold(set: BitSetArray<4>) -> u32 {
    black_box(set).iter().rfold(0, |acc, x| acc.wrapping_add(x))
}

#[library_benchmark]
#[bench::full_100(FULL_SET)]
#[bench::half_100(HALF_EMPTY_SET)]
#[bench::empty_100(EMPTY_SET)]
#[bench::random_100(RANDOM_SET)]
fn nth_forward(set: BitSetArray<4>) -> u32 {
    let mut acc = 0;
    for n in 0..(BitSetArray::<4>::CAPACITY) {
        let index = black_box(set)
            .iter()
            .nth(black_box(n as usize))
            .unwrap_or_default();
        acc += index;
    }
    acc
}

#[library_benchmark]
#[bench::all_100(BitSetArray::ALL)]
#[bench::half_100(HALF_EMPTY_SET)]
#[bench::empty_100(EMPTY_SET)]
#[bench::random_100(RANDOM_SET)]
fn nth_back(set: BitSetArray<4>) -> u32 {
    let mut acc = 0;
    for n in 0..(BitSetArray::<4>::CAPACITY) {
        let index = black_box(set)
            .iter()
            .nth_back(black_box(n as usize))
            .unwrap_or_default();
        acc += index;
    }
    acc
}

#[library_benchmark]
#[bench::half_100(HALF_EMPTY_SET)]
fn iter_subsets(set: BitSetArray<4>) -> u32{
    set.iter_subsets(3).map(|x|x.count_const()).sum()
}

#[library_benchmark]
fn is_subset() -> usize {
    let all = black_box(BitSetArray::<4>::ALL);
    let mut count = 0;
    for index in [63, 127, 191, 255] {
        let set = black_box(BitSetArray::EMPTY.with_inserted(index));

        if set.is_subset_const(&all) {
            count += 1;
        }
    }

    count
}

#[library_benchmark]
fn create_from_fn() -> BitSetArray<4> {
    BitSetArray::from_fn(|x| x % black_box(3) == 0)
}

#[library_benchmark]
#[bench::evens(setup=array_of_evens)]
fn swap_bits_arr(mut arr: BitSetArray<2>) -> BitSetArray<2> {
    arr.swap_bits_const(12, 111);
    arr.swap_bits_const(11, 22);
    arr
}

fn array_of_evens() -> BitSetArray<2> {
    BitSetArray::from_fn(|x| x % 2 == 0)
}

#[library_benchmark]
#[bench::evens(setup=vec_of_evens)]
fn swap_bits_vec(mut vec: BitSetVec) -> BitSetVec {
    vec.swap_bits(11, 111);
    vec.swap_bits(11, 22);
    vec
}

fn vec_of_evens() -> BitSetVec {
    BitSetVec::from_fn(128, |x| x % 2 == 0)
}



library_benchmark_group!(
    name = sum_elements;
    benchmarks = sum_all_elements_with_sum, sum_all_elements_next, sum_all_elements_next_back, sum_all_elements_fold, sum_all_elements_rfold
);

library_benchmark_group!(
    name = nth;
    benchmarks = bit_set_nth, nth_forward, nth_back
);

library_benchmark_group!(
    name = subset;
    benchmarks = is_subset
);

library_benchmark_group!(
    name = from_fn;
    benchmarks = create_from_fn
);

library_benchmark_group!(
    name=swap_bits;
    benchmarks=swap_bits_arr, swap_bits_vec
);

library_benchmark_group!(
    name=subsets_iter;
    benchmarks=iter_subsets
);

main!(
    library_benchmark_groups = swap_bits,
    sum_elements,
    subset,
    from_fn,
    nth,
    subsets_iter
);
