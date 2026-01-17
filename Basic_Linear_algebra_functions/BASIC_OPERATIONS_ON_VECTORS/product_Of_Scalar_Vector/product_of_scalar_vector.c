/*

*/

#include <stdio.h>

/*@ 
    requires \valid(a + (0 .. len - 1)); 

    requires \valid(result + (0 .. len - 1)); 
    requires \separated(a + (0 .. len - 1),result + (0 .. len - 1)); 
    requires len > 0; 

    ensures \forall integer i; 0 <= i < len ==> result[i] == a[i] * lambda; 
    assigns result[0 .. len - 1]; 
*/
void product_of_scalar_vector(float lambda, float *a, float *result, size_t len) {
   size_t i = 0;
    /*@ 
        loop invariant 0 <= i <= len; 
        loop invariant \forall integer j; 0 <= j < i ==> result[j] == a[j] * lambda; 
        loop assigns i, result[0 .. len - 1]; 
        loop variant len - i;
    */
    for (i = 0; i < len; i++) {
        result[i] = a[i] * lambda; 
    }
}

/*

int main() {
    int a[] = {1, 2, 3, 4, 5};
    int b[] = {6, 7, 8, 9, 10};
    size_t len = sizeof(a) / sizeof(a[0]);
    int result[len];

    product_of_scalar_vector(a, b, result, len);

    printf("Result array: ");
    for (size_t i = 0; i < len; i++) {
        printf("%d ", result[i]);
    }
    

    return 0;
}

*/