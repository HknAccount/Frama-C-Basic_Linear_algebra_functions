/*
frama-c -wp -wp-model real subtraction
_Of_Matrix_2d_Finite_Float.c
[kernel] Parsing subtraction_Of_Matrix_2d_Finite_Float.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 22 goals scheduled
[wp] Proved goals:   24 / 24
  Terminating:       1
  Unreachable:       1
  Qed:              14 (13ms-12ms-61ms)
  Alt-Ergo 2.5.4:    8 (16ms-50ms-185ms)
*/


#include <stdio.h>
#define rows        3
#define columns        4

/*@
   
    requires \valid( arr[0 .. (rows-1)]+(0..(columns-1)) );
    requires \valid( arr_two[0 .. (rows-1)]+(0..(columns-1)) );
    requires \valid( arr_res[0 .. (rows-1)]+(0..(columns-1)) );	
	requires \separated( arr[0 .. (rows-1)]+(0..(columns-1)),arr_two[0 .. (rows-1)]+(0..(columns-1)),arr_res[0 .. (rows-1)]+(0..(columns-1)));	
    assigns arr_res[0 .. (rows-1)][0..(columns-1)];
    ensures \forall integer a,b; 0<=a<rows && 0<=b<columns ==> arr_res[a][b] == arr[a][b] - arr_two[a][b];
*/
void subtraction_of_matrices_2D(float arr[rows][columns],float arr_two[rows][columns],float arr_res[rows][columns] ){
    /*@
        loop invariant 0 <= i <= rows;
        loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_res[a][b] == arr[a][b] - arr_two[a][b];
        loop assigns i, arr_res[0 .. (rows-1)][0..(columns-1)];
        loop variant rows - i;
    */
    for(int i=0; i<rows; i++) {
        /*@
            loop invariant 0 <= j <= columns;
            loop invariant \forall integer a,b; 0<=a<i && 0<=b<columns ==> arr_res[a][b] == arr[a][b] - arr_two[a][b];
            loop invariant \forall integer b; 0<=b<j ==> arr_res[i][b] == arr[i][b] - arr_two[i][b];
            loop assigns j, arr_res[i][0..(columns-1)];
            loop variant columns - j;
        */
        for(int j=0; j<columns; j++) {
            arr_res[i][j] = arr[i][j] - arr_two[i][j];
        }
    }
}

/*
void print_matrix(float matrix[ROWS][COLUMNS]) {
    for (int i = 0; i < ROWS; i++) {
        for (int j = 0; j < COLUMNS; j++) {
            printf("%f ", matrix[i][j]);
        }
        printf("\n");
    }
}

int main() {
    float arr[ROWS][COLUMNS] = {
        {1.0, 2.0, 3.0},
        {4.0, 5.0, 6.0},
        {7.0, 8.0, 9.0}
    };

    float arr_two[ROWS][COLUMNS] = {
        {9.0, 8.0, 7.0},
        {6.0, 5.0, 4.0},
        {3.0, 2.0, 1.0}
    };

    float arr_res[ROWS][COLUMNS] = {0};

    subtraction_of_matrices_2D(arr, arr_two, arr_res);

    printf("Result of subtraction:\n");
    print_matrix(arr_res);

    return 0;
}
*/