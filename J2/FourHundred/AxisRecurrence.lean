module

public import J2.FourHundred.AxisShape

/-! # An eight-term recurrence for the fractional powers -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

def cell (f : K[X]) (i j : ℕ) := if j ≤ i then f.coeff (i-j) else 0

theorem Fits.recursion [CharZero K] {D : Params K} (h : Fits D p)
    (hj : Jet m 3 24 p g) (i : ℕ) (hi : i < 24) :
    (3:K)*i*g.coeff i =
      (((m:K)+3)*2-3*i)*(3*D.a)*cell g i 2+
      (((m:K)+3)*3-3*i)*(3*D.b)*cell g i 3+
      (((m:K)+3)*4-3*i)*(3*D.a^2)*cell g i 4+
      (((m:K)+3)*5-3*i)*(6*D.a*D.b+D.l)*cell g i 5+
      (((m:K)+3)*6-3*i)*(D.a^3+3*D.b^2+D.m)*cell g i 6+
      (((m:K)+3)*7-3*i)*(3*D.a^2*D.b+D.a*D.l)*cell g i 7+
      (((m:K)+3)*8-3*i)*(3*D.a*D.b^2+D.a*D.m+D.b*D.l+D.r)*cell g i 8+
      (((m:K)+3)*9-3*i)*(D.b^3+D.b*D.m+D.t)*cell g i 9 := by
  let F (j : ℕ) := (((m:K)+3)*(j+1)-3*i)*p.coeff (j+1)*cell g i (j+1)
  have he : (3:K)*i*g.coeff i = ∑ j ∈ Finset.range 9, F j := by
    rw [Finset.sum_subset (Finset.range_mono (show 9 ≤ max i 9 by omega)) (f := F)
      (by
        intro j _ hn
        simp only [Finset.mem_range] at hn
        simp [F,coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt (by omega : 9 < j+1))])]
    rw [← Finset.sum_subset (Finset.range_mono (le_max_left i 9)) (f := F)
      (by
        intro j _ hn
        simp only [Finset.mem_range] at hn
        simp [F,cell,hn])]
    have hr := hj.recurrence i hi
    norm_num only [Nat.cast_ofNat] at hr
    rw [hr]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp [F,cell,hj]
  rw [he]
  norm_num [F,Finset.sum_range_succ,h.c1,h.c2,h.c3,h.c4,h.c5,h.c6,h.c7,h.c8,h.c9]

end J2.FourHundred.Axis
