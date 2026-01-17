/*
hari@DESKTOP-574TPUU:/mnt/e/SUMMERINTERN/CPrograms$ frama-c -wp -wp-model real norm_One_Array_Functional_Contracts.c
[kernel] Parsing test.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 11 goals scheduled
[wp] Proved goals:   13 / 13
  Terminating:       1
  Unreachable:       1
  Qed:               9 (2ms-1ms-10ms)
  Alt-Ergo 2.5.4:    2 (13ms-27ms)
*/


/*@
  axiomatic Sum_abs_array {

    logic real abs(float x) = (x < 0.00) ? -x : x; 
	
    logic real sum_abs(float* array, integer begin, integer end) reads array[begin .. (end-1)];  
	
    axiom empty_abs:
      \forall float* a, integer b, e; b >= e ==> sum_abs(a, b, e) == 0.00;

    axiom range_abs:
      \forall float* a, integer b, e; b < e ==> sum_abs(a, b, e) == sum_abs(a, b, e-1) + abs(a[e-1]);
 }
*/

/*@
  requires len > 0; // The array length must be greater than zero.
  requires \valid(a + (0 .. len - 1)); // The array must be valid for the given range.
  ensures \result == sum_abs(a, 0, len); // The result is the sum of absolute values of the array elements.
  assigns \nothing; // The function does not modify any variable.
*/

float sumArray(float *a, int len) {
  float res = 0;

  /*@
    loop invariant 0 <= i <= len;
    loop invariant res == sum_abs(a, 0, i);
    loop assigns i, res;
    loop variant len - i;
  */
  for (int i = 0; i < len; i++) {
    res += (a[i] >= 0 ? a[i] : -a[i]);
  }

  return res;
}
