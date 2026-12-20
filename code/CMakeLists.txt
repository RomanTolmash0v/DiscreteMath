cmake_minimum_required(VERSION 3.16)
project(HW4 CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_executable(minesweeper mineswinger_5_3.cpp)
add_executable(checker checker_6_4.cpp)
add_executable(miter miter_7_4.cpp)