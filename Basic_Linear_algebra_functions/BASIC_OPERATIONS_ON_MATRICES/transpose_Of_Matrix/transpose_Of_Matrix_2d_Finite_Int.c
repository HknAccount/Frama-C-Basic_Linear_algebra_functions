/*
 frama-c -wp transpose_Of_Matrix_2d_Finite_Int.c
[kernel] Parsing transpose_Of_Matrix_2d_Finite_Int.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 22 goals scheduled
[wp] Proved goals:   24 / 24
  Terminating:       1
  Unreachable:       1
  Qed:              14 (8ms-8ms-36ms)
  Alt-Ergo 2.5.4:    8 (18ms-40ms-98ms)

*/

#include <stdio.h>

#define rows        5
#define columns        10

/*@
   
    requires \valid( arr[0 .. (rows-1)]+(0..(columns-1)) );
	
    requires \valid( arr_transpose[0 .. (columns-1)]+(0..(rows-1)) );
	
	requires \separated( arr[0 .. (rows-1)]+(0..(columns-1)),arr_transpose[0 .. (columns-1)]+(0..(rows-1)));
	
    assigns arr_transpose[0 .. (columns-1)][0..(rows-1)];
    ensures \forall integer a,b; 0<=a<rows && 0<=b<columns ==> arr_transpose[b][a] == arr[a][b];
*/
void transpose_of_a_matrix_2D_int(int arr[rows][columns],int arr_transpose[columns][rows]){
    /*@
        loop invariant 0 <= i <= rows;
        loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_transpose[b][a] == arr[a][b];
        loop assigns i, arr_transpose[0 .. (columns-1)][0..(rows-1)];
        loop variant rows - i;
    */
    for(int i=0; i<rows; i++) {
        /*@
            loop invariant 0 <= j <= columns;
            loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_transpose[b][a] == arr[a][b];
            loop invariant \forall integer b; 0<=b<j ==> arr_transpose[b][i] == arr[i][b];
            loop assigns j, arr_transpose[0..(columns-1)][i];
            loop variant columns - j;
        */
        for(int j=0; j<columns; j++) {
            arr_transpose[j][i] = arr[i][j];
        }
    }
}

/*
int main() {
    int arr[ROWS][COLUMNS] = {
        {1, 2, 3, 4},
        {5, 6, 7, 8},
        {9, 10, 11, 12}
    };

    int arr_transpose[COLUMNS][ROWS];

    init_2D_2(arr, arr_transpose);

    printf("Original array:\n");
    for (int i = 0; i < ROWS; i++) {
        for (int j = 0; j < COLUMNS; j++) {
            printf("%d ", arr[i][j]);
        }
        printf("\n");
    }

    printf("\nTransposed array:\n");
    for (int i = 0; i < COLUMNS; i++) {
        for (int j = 0; j < ROWS; j++) {
            printf("%d ", arr_transpose[i][j]);
        }
        printf("\n");
    }

    return 0;
}
*/