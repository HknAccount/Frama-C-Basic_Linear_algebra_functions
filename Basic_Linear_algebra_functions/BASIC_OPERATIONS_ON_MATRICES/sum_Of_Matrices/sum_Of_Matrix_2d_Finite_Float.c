/*
 frama-c -wp -wp-model real sum_Of_Matrix_2d_Finite_Float.c
[kernel] Parsing sum_Of_Matrix_2d_Finite_Float.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 22 goals scheduled
[wp] Proved goals:   24 / 24
  Terminating:       1
  Unreachable:       1
  Qed:              14 (13ms-14ms-62ms)
  Alt-Ergo 2.5.4:    8 (12ms-45ms-171ms)
*/

#include <stdio.h>

#define rows        5
#define columns        10

/*@
   
    requires \valid( arr[0 .. (rows-1)]+(0..(columns-1)) );
    requires \valid( arr_two[0 .. (rows-1)]+(0..(columns-1)) );
    requires \valid( arr_res[0 .. (rows-1)]+(0..(columns-1)) );	
	requires \separated( arr[0 .. (rows-1)]+(0..(columns-1)),arr_two[0 .. (rows-1)]+(0..(columns-1)),arr_res[0 .. (rows-1)]+(0..(columns-1)));	
    assigns arr_res[0 .. (rows-1)][0..(columns-1)];
    ensures \forall integer a,b; 0<=a<rows && 0<=b<columns ==> arr_res[a][b] == arr[a][b] + arr_two[a][b];
*/
void sum_of_matrices_2D(float arr[rows][columns],float arr_two[rows][columns],float arr_res[rows][columns] ){
    /*@
        loop invariant 0 <= i <= rows;
        loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_res[a][b] == arr[a][b] + arr_two[a][b];
        loop assigns i, arr_res[0 .. (rows-1)][0..(columns-1)];
        loop variant rows - i;
    */
    for(int i=0; i<rows; i++) {
        /*@
            loop invariant 0 <= j <= columns;
            loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_res[a][b] == arr[a][b] + arr_two[a][b];
            loop invariant \forall integer b; 0<=b<j ==> arr_res[i][b] == arr[i][b] + arr_two[i][b];
            loop assigns j, arr_res[i][0..(columns-1)];
            loop variant columns - j;
        */
        for(int j=0; j<columns; j++) {
            arr_res[i][j] = arr[i][j] + arr_two[i][j];
        }
    }
}

/*
int main() {
    float arr[rows][columns] = {
        {1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0},
        {2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, 3.0},
        {3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 3.7, 3.8, 3.9, 4.0},
        {4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9, 5.0},
        {5.1, 5.2, 5.3, 5.4, 5.5, 5.6, 5.7, 5.8, 5.9, 6.0}
    };

    float arr_two[rows][columns] = {
        {0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0},
        {1.1, 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 2.0},
        {2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, 3.0},
        {3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 3.7, 3.8, 3.9, 4.0},
        {4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7, 4.8, 4.9, 5.0}
    };

    float arr_res[rows][columns];

    sum_of_matrices_2D(arr, arr_two, arr_res);

    printf("Original array 1:\n");
    for (int i = 0; i < rows; i++) {
        for (int j = 0; j < columns; j++) {
            printf("%.1f ", arr[i][j]);
        }
        printf("\n");
    }

    printf("\nOriginal array 2:\n");
    for (int i = 0; i < rows; i++) {
        for (int j = 0; j < columns; j++) {
            printf("%.1f ", arr_two[i][j]);
        }
        printf("\n");
    }

    printf("\nSum of the two arrays:\n");
    for (int i = 0; i < rows; i++) {
        for (int j = 0; j < columns; j++) {
            printf("%.1f ", arr_res[i][j]);
        }
        printf("\n");
    }

    return 0;
}
*/