/*
% frama-c -wp -wp-model real -wp-prover cvc4,z3,alt-ergo  sum_Of_Vector.c
[kernel] Parsing sum_Of_Vector.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 12 goals scheduled
[wp] Proved goals:   12 / 12
  Qed:             7
  Alt-Ergo :       4 (67ms-173ms-424ms)
  CVC4 1.8:        1 (230ms)

*/
#include <stdio.h>

/*@ 
    requires \valid(a + (0 .. len - 1)); 
    requires \valid(b + (0 .. len - 1)); 
    requires \valid(result + (0 .. len - 1)); 
    requires \separated(a + (0 .. len - 1),b + (0 .. len - 1),result + (0 .. len - 1)); 
    requires len > 0; 

    ensures \forall integer i; 0 <= i < len ==> result[i] == a[i] + b[i]; 
    assigns result[0 .. len - 1]; 
*/
void sum_of_vector(float *a, float *b, float *result, size_t len) {
   size_t i = 0;
    /*@ 
        loop invariant 0 <= i <= len; 
        loop invariant \forall integer j; 0 <= j < i ==> result[j] == a[j] + b[j]; 
        loop assigns i, result[0 .. len - 1]; 
        loop variant len - i;
    */
    for (i = 0; i < len; i++) {
        result[i] = a[i] + b[i]; 
    }
}


/*

int main() {
    int a[] = {1, 2, 3, 4, 5};
    int b[] = {6, 7, 8, 9, 10};
    size_t len = sizeof(a) / sizeof(a[0]);
    int result[len];

    sum_of_vector(a, b, result, len);

    printf("Result array: ");
    for (size_t i = 0; i < len; i++) {
        printf("%d ", result[i]);
    }
    

    return 0;
}

*/
