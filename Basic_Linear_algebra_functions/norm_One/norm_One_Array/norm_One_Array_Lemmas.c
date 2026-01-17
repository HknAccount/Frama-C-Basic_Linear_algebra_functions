/*@
  axiomatic Sum_abs_array {

	logic integer abs(int x) = (x < 0) ? -x : x;

logic integer sum_abs(int* array, integer begin, integer end) = 
    (begin >= end) ? 0 : (sum_abs(array, begin, end - 1) + abs(array[end - 1]));

lemma empty_abs: \forall int* a, integer b, e; (b >= 0 && b >= e) ==> sum_abs(a, b, e) == 0;

lemma range_abs: \forall int* a, integer b, e; (b >= 0 && b < e) ==> sum_abs(a, b, e) == sum_abs(a, b, e - 1) + abs(a[e - 1]);

lemma ind: \forall integer b,e; (b >=0 && b < e) ==> (b==e-1 || b < e-1);
lemma lemma1:   \forall int* a, integer b, e; (b >= 0 && b >= e) ==> sum_abs(a, b, e) >= 0;
lemma lemma2:   \forall int* a, integer b, e; (b >= 0 && b < e && sum_abs(a,b,e-1) >= 0) ==> sum_abs(a, b, e) >= 0;
axiom lemma3:   \forall int* a, integer b, e; (b >= 0 && b < e) ==> sum_abs(a, b, e) >= 0;
lemma labs: \forall int x; abs(x) >= 0;

    lemma norm_is_positive:
     \forall int* a, integer b, e; (b >= 0 && b <= e) ==> sum_abs(a, b, e) >= 0;

 }
*/