# Gomoku AI (v1 → v8) & Local Web Arena

Bộ sưu tập các phiên bản phát hành chính thức của engine Cờ Caro 15×15 Freestyle từ **v1** đến **v8** (C++17 AVX2 + NNUE/MixNet) kèm giao diện web chơi trực tiếp trên máy (`gomoku-arena`).

## Danh sách phiên bản

| Phiên bản | Thư mục / Tệp chính | Trọng số & Book | Kiến trúc cốt lõi |
|---|---|---|---|
| **v1** | `gomoku-arena/engine/gomoku_v1.cpp` (`.exe`) | — | HCE + PVS đơn luồng + VCT cơ bản |
| **v2** | `gomoku-arena/engine/gomoku_v2.cpp` (`.exe`) | — | Lazy SMP đa luồng + DF-PN VCT + HCE |
| **v3** | `gomoku-v3/gomoku_v3.cpp` (`.exe`) | `v3.nnue` | Pattern NNUE đầu tiên + PVS + DF-PN |
| **v4 / v5** | `gomoku-v4/gomoku_v4.cpp` (`.exe`) | `v4.mixnet`, `v5.mixnet`, `v4/v5_book.txt` | 9-cell MixNet + Opening Book |
| **v6 / v6.1** | `gomoku-v6/gomoku_v6.cpp` (`.exe`, `gomoku_v61.exe`) | `v6.mixnet`, `v6_book.txt` | Policy + Value MixNet + Dual-color Book |
| **v7** | `gomoku-v7/gomoku_v7.cpp` (`.exe`) | `v7.mixnet`, `v6_book.txt` | Per-Side Lazy 9-cell MixNet (`EMB_DIM=16`), 4-way TT, Persistent DF-PN |
| **v8** | `gomoku-v8/gomoku_v8.cpp` (`.exe`) | `v8_champion.mixnet`, `v6_book.txt` | **11-cell Hierarchical Folded `MixNetV8` (`INT16` AVX2, `EMB_DIM=32`) + Dynamic Policy Head + Bitmask In-Tree VCF + Softmax Policy-LMR** |
| **Web Arena** | `gomoku-arena/` (`server.js`, `public/`) | Dùng `v1` hoặc `v8` | Giao diện web 15×15 local tại `http://localhost:3456` |

## Chạy Web Arena local

```powershell
cd gomoku-arena

# Chạy bản v1 (mặc định)
node server.js

# Hoặc chạy bản mạnh nhất v8
$env:ENGINE="v8"; node server.js
```

Sau đó mở trình duyệt tại `http://localhost:3456`.

## Biên dịch engine C++ (MinGW g++ / AVX2)

```powershell
cd gomoku-v8
g++ -O3 -march=native -mavx2 -mfma -funroll-loops -std=c++17 -pthread gomoku_v8.cpp -o gomoku_v8.exe
.\gomoku_v8.exe --verify-mixnet --weights v8_champion.mixnet
```
