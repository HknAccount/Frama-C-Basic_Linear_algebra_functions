/*
 frama-c -wp subtraction_Of_Matrix_2d_Finite_Int.c
[kernel] Parsing subtraction_Of_Matrix_2d_Finite_Int.c (with preprocessing)
[wp] Warning: Missing RTE guards
[wp] 22 goals scheduled
[wp] Proved goals:   24 / 24
  Terminating:       1
  Unreachable:       1
  Qed:              14 (7ms-8ms-39ms)
  Alt-Ergo 2.5.4:    8 (8ms-35ms-120ms)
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
void subtraction_of_matrices_2D(int arr[rows][columns],int arr_two[rows][columns],int arr_res[rows][columns] ){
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
void subtraction_of_matrices_2D(int arr[rows][columns], int arr_two[rows][columns], int arr_res[rows][columns]);

int main() {
    int arr[rows][columns] = {
        {10, 20, 30, 40},
        {50, 60, 70, 80},
        {90, 100, 110, 120}
    };

    int arr_two[rows][columns] = {
        {1, 2, 3, 4},
        {5, 6, 7, 8},
        {9, 10, 11, 12}
    };

    int arr_res[rows][columns];

    subtraction_of_matrices_2D(arr, arr_two, arr_res);

    printf("Resultant matrix after subtraction:\n");
    for (int i = 0; i < rows; i++) {
        for (int j = 0; j < columns; j++) {
            printf("%d ", arr_res[i][j]);
        }
        printf("\n");
    }

    return 0;
}

void subtraction_of_matrices_2D(int arr[rows][columns], int arr_two[rows][columns], int arr_res[rows][columns] ){
    for(int i=0; i<rows; i++) {
        for(int j=0; j<columns; j++) {
            arr_res[i][j] = arr[i][j] - arr_two[i][j];
        }
    }
}*/