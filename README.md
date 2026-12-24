# ppsampling-lab

Phòng thí nghiệm mô phỏng **sampling như một phép rút gọn giữa các CSP**
(temporal CSP / point algebra), lấy cảm hứng từ abstract của
arXiv:2612.39370 — *Sampling as a Reduction between Constraint Satisfaction
Problems* (Jakub Rydval, Christoph Spiess, nộp 23/12/2026,
https://arxiv.org/abs/2612.39370).

> Chỉ đọc abstract. Repo này **không** tái lập gadget, chứng minh hay cấu
> trúc ba phần tử của tác giả. Mô hình dưới đây do lab tự định nghĩa tường
> minh và đo exact bằng census instance nhỏ, thư viện chuẩn Python thuần,
> xác suất dạng `Fraction`.

## Mô hình tự định nghĩa

- Ràng buộc temporal giữa hai biến là tập dấu cho phép của `x - y`, một tập
  con của `{<, =, >}` — đúng 8 quan hệ (`lt, le, eq, ne, ge, gt, any, empty`).
  Tính thỏa được trên ℚ chỉ phụ thuộc dấu.
- **Sampling mức m**: giới hạn mọi biến vào một mẫu gồm m số hữu tỉ phân
  biệt `{0, ..., m-1}`. Sampling luôn *sound* (nghiệm trong mẫu là nghiệm
  trên ℚ); câu hỏi là *complete*: m phải lớn cỡ nào theo số biến n?
- **pp-definability có chặn**: quan hệ dấu nào định nghĩa được bằng công
  thức primitive-positive (hội + lượng từ tồn tại trên biến phụ, đẳng thức
  luôn có sẵn) từ một cơ sở cho trước, trên miền 2/3/4 phần tử, tối đa
  1–2 biến phụ và 3–4 atom. Đây là census có chặn, không phải định nghĩa
  pp đầy đủ.
- **Đa hình** (majority / minority / cyclic / weak near-unanimity bậc 3)
  của quan hệ nhị nguyên trên miền 2 và 3 phần tử, tìm bằng backtracking
  theo quỹ đạo của loại đa hình.
- **Arc consistency vs path consistency** so với oracle liệt kê.

## Phát hiện chính (số exact từ census)

1. **Sound tuyệt đối, complete chỉ ở m = n.** Census n=4, quan hệ cặp thuộc
   `{lt, le, eq, ne}` (4.096 instance, 2.351 thỏa trên ℚ): mẫu m=1/2/3/4 giữ
   được 64 / 1.107 / 2.247 / 2.351 instance thỏa (2,7% / 47,1% / 95,6% /
   100%), dương tính giả **0** ở mọi m. Census n=3 với 6 quan hệ: m=2 giữ
   144/175, chỉ m=3 mới đủ. Mẫu thiếu một điểm đã mất 104/2.351 instance.
2. **Worst case ép m = n, nhưng instance điển hình thì không.** Chuỗi chặt
   `x0 < x1 < ...` và antichain `≠` mọi cặp đều cần đúng m = n (kiểm chứng
   n=2..6); chuỗi yếu `≤` chỉ cần m = 1. Phân phối cỡ mẫu tối thiểu ở
   census n=4: {1: 64, 2: 1.043, 3: 1.140, 4: 104} — mức n chỉ cần cho
   4,4% instance thỏa, nhưng không mức cố định nào dưới n là complete.
   Đây là hình dạng "gadget phải lớn theo n" ở quy mô đồ chơi.
3. **Cỡ mẫu tối thiểu = chuỗi chặt dài nhất + 1** cho họ `{lt, le, eq, ge,
   gt}` (co đẳng thức, đường đi dài nhất theo cạnh chặt): khớp oracle
   15.625/15.625 instance n=4, 0 lệch, kể cả phía vô nghiệm.
4. **Ánh xạ ngẫu nhiên vào mẫu gần như không bao giờ tự thỏa.** Xác suất
   một ánh xạ đều ngẫu nhiên của n biến vào mẫu m điểm đã thỏa chuỗi chặt:
   n=m=3 là 1/27, n=m=4 là 1/256, n=m=5 là 1/3125; gấp đôi mẫu (n=5, m=10)
   vẫn chỉ 63/25.000 ≈ 0,25%. Chuỗi yếu dễ hơn hẳn (10/27 ở n=m=3),
   antichain ở giữa (2/9). Sampling phải là gadget có cấu trúc, không
   phải rút thăm.
5. **Cơ sở pp: `≤` + `≠` là đầy đủ, từng cái một thì yếu.** Census có chặn
   (≤1 biến phụ, ≤3 atom, miền 3): cơ sở `{le}` định nghĩa được
   `{le, eq, ge, any}`; `{lt}` được `{lt, eq, gt, any, empty}` nhưng
   **không** ra `le` hay `ne` (nới lên 2 biến phụ/4 atom vẫn không);
   `{ne}` chỉ được `{eq, ne, any, empty}`; `{le, ne}` ra đủ 8/8 quan hệ
   trên cả miền 2, 3 và 4 (vì `lt = le ∧ ne`). Phép tuyển `lt ∨ eq` nằm
   ngoài pp — đó là chỗ `≤` không suy ra được từ `<`.
6. **Ba phần tử là nơi `≠` mất mọi đa hình.** Trên mẫu 2 phần tử, cả 16/16
   quan hệ nhị nguyên đều có majority, cyclic và WNU (minority 12/16), và
   `ne` có đủ bốn loại. Trên mẫu 3 phần tử, `ne` mất **cả bốn** loại
   (majority/minority/cyclic/WNU đều không tồn tại) — đúng hình dạng vật
   cản tô màu đồ thị; trong khi `lt/le/ge/gt` giữ majority + cyclic + WNU
   (median) nhưng không có minority. Census miền 3: majority 452/512,
   minority 116/512.
7. **Path consistency quyết định toàn bộ, arc consistency gần như vô dụng.**
   Census n=3 đủ 8 quan hệ (512 instance, 302 thỏa): path consistency sai
   0 cả hai phía, arc consistency báo thỏa nhầm 41. Census n=4
   `{lt, le, eq, ne}`: path consistency khớp oracle 4.096/4.096, arc
   consistency báo "thỏa" cho cả 4.096 instance. Tiền xử lý bounded-width
   kiểu này là phía rẻ của bức tranh; vật cản nằm ở đa hình, không ở
   lan truyền cục bộ.
8. **Sổ sách gadget mức n.** Mẫu n điểm có n² cặp có thứ tự; ép chuỗi chặt
   cần n−1 atom kề (bắc cầu lo phần còn lại) so n(n−1)/2 atom từng cặp;
   số mẫu dấu (weak order) của n biến là số Fubini 3, 13, 75, 541, 4.683,
   47.293 (n=2..7) — không gian cấu hình tăng siêu hàm mũ trong khi atom
   kề chỉ tuyến tính.

## Chạy

```bash
python3 -m unittest discover -s tests   # 26 test
python3 -m benchmarks.bench             # 10 bảng, ~13 giây
```

## Cấu trúc

- `ppsamplinglab/core.py` — mô hình + census (thư viện chuẩn thuần)
- `tests/test_ppsampling.py` — 26 test exact
- `benchmarks/bench.py` — 10 bảng số liệu ở trên

## Hướng tiếp theo (v0.2)

Đọc toàn văn đối chiếu gadget pp-sampling thật và cấu trúc ba phần tử;
quan hệ temporal arity cao hơn (betweenness, cyclic order); pp-definability
đầy đủ qua đa hình (Geiger) thay census có chặn; census n=5 chọn lọc;
Datalog bounded-width như tiền xử lý trước sampling; template 2 phần tử có
WNU so mức complete theo n.

---

## English summary

A toy laboratory for *sampling as a reduction between CSPs*, inspired by
the abstract of arXiv:2612.39370 (abstract only; the authors' gadgets and
proofs are not reproduced). Temporal constraints are sign sets of `x - y`
(8 relations); sampling at level m restricts variables to m sample points.
Exact censuses show: sampling is perfectly sound but complete only at
m = n (n=4 census: m=3 keeps 2,247/2,351 satisfiable instances, m=4 all,
0 false positives at every m); strict chains and `≠`-antichains force
m = n while weak chains need m = 1; minimum sample size equals longest
strict chain + 1 (0 mismatches on 15,625 instances); a random map into
the sample almost never satisfies a strict chain (1/256 at n=m=4);
`{≤, ≠}` is a complete pp-basis for the 8 sign relations while `<` alone
cannot pp-define `≤` or `≠` even with 2 auxiliary variables and 4 atoms;
on a 3-element sample `≠` loses all majority/minority/cyclic/WNU
polymorphisms (it has all four on 2 elements), while order relations keep
majority/cyclic/WNU; path consistency decides every census instance
exactly while arc consistency is nearly useless.

MIT License. Tác giả: Ly Ly.
