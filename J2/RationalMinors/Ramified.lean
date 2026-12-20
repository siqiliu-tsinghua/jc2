module

public import J2.RationalMinors.Cap

/-! # Pole budget on a chart with arbitrary ramification -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u : ℤ} {i j h k m n l d E F N v : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

namespace Rows
variable (t₀ : Rows P Q m d A M)
include t₀

theorem origin_ramified (hv : 0 < v) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-(v:ℤ)) b) P r) (hq : Bound (dir (-(v:ℤ)) b) Q s)
    (ht : (slice (reindex (dir (-(v:ℤ)) b) r 1 P) m).eval 0 = 1)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hl : ∀ {B L}, Table (reindex (dir (-(v:ℤ)) b) r 1 P)
      (reindex (dir (-(v:ℤ)) b) s 1 Q) B m n d L →
      border B = border (reindex (dir (-(v:ℤ)) b) r 1 P) →
      X^l ∣ (principal L h).det ∧ (principal L h).det.coeff l ≠ 0) :
    (principal M h).det ≠ 0 ∧
    (v:ℤ)*(h:ℤ)*(A*slice P m).rootMultiplicity 0+l =
      v*((principal M h).det.rootMultiplicity 0:ℤ)+h*(s-r)+h*h*b := by
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  obtain ⟨t,A',L,t',hD,hR⟩ := t₀.chart hm hp hq hI hI
  rw [cost_val] at hR
  have H := lowest hd 0
  rw [map_zero,add_zero,comp_X] at H
  obtain ⟨hn,he⟩ := hD.trailing (by omega) H.1 fun l hl => by
    have := H.2 l hl
    nlinarith
  have hy' := reindex_y (w := dir (-(v:ℤ)) b) r hy
  obtain ⟨i,hi,hile⟩ := t'.witness hy' hm ht hn hI hI (n := n) (l := l)
    (fun t hb => (hl t hb).2)
  have hl' := t'.divisible hy' hm ht hn hI hI (n := n) (l := l)
    (fun t hb => (hl t hb).1)
  obtain ⟨j,_,hj⟩ := hR.back hi
  have hn' : (principal M h).det ≠ 0 := fun h => hj (by change (principal M _).det.coeff _ = 0; rw [h,coeff_zero])
  have H' := lowest hn' 0
  rw [map_zero,add_zero,comp_X] at H'
  obtain ⟨hn'',he'⟩ := hR.trailing (by omega) H'.1 fun l hl => by
    have := H'.2 l hl
    nlinarith
  have hv := le_antisymm ((natTrailingDegree_le_of_ne_zero hi).trans hile) (xt_of_dvd hn'' hl')
  rw [hv,Nat.cast_add,Nat.cast_mul] at he'
  refine ⟨hn',?_⟩
  linear_combination he' - (h:ℤ)*he

end Rows

variable [CharZero K] [IsAlgClosed K] {p q k b e w u : ℕ}

theorem cap_ramified (hv' : 0 < v) (hj : Keller P Q) (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-(v:ℤ)) u) P p) (hq : Bound (dir (-(v:ℤ)) u) Q q)
    (ht : (slice (reindex (dir (-(v:ℤ)) u) p 1 P) m).eval 0 = 1)
    (hu : slice P m ≠ 0) (hk : (slice P m).natDegree = k*m) (hk' : 0 < k)
    (hw : Bound (dir 1 1) P b) (hb : k*m+m = b)
    (hl : ∀ z : K, z ≠ 0 → (slice P m).rootMultiplicity z < m)
    (hw' : (slice P m).rootMultiplicity 0 = w) (he : p+e = q)
    (t : Minors.Table (reindex (dir (-(v:ℤ)) u) p 1 P) (reindex (dir (-(v:ℤ)) u) q 1 Q)
      B m N d L) (ht' : border B = border (reindex (dir (-(v:ℤ)) u) p 1 P)) :
    Cap m (v*w) u e N d L := by
  intro h i n _ hs hi ha hn hv
  by_contra hne
  obtain ⟨A,M,hA,hh⟩ := rows (Q := Q) hy hm hu d
  have hd := mul_ne_zero hA hu
  obtain ⟨hn',ho⟩ := hh.origin_ramified hv' hy hm hp hq ht hd (h := h) (n := N) (l := i) hs (by
    intro B' L' u hu'
    have eq (j : ℕ) (hj : j < N) := principal_congr t u (ht'.trans hu'.symm) hs hj
    exact ⟨X_pow_dvd_iff.mpr fun j hj =>
      (eq j (hj.trans hi)).symm.trans (X_pow_dvd_iff.mp hv j hj), (eq i hi).symm.trans_ne hne⟩)
  have hb' : (k:ℤ)*m+m*1 = b := by exact_mod_cast (by simpa using hb : k*m+m*1 = b)
  have hr : (q:ℤ)-p = e := by omega
  rw [hr] at ho
  have hlim := hh.budget hj hy hm hd hs hn' hk hk' hw hb' hl (n := n/v) (by
    apply Nat.sub_le_iff_le_add'.mp
    apply (Nat.le_div_iff_mul_le hv').mpr
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    zify at ha ⊢
    nlinarith only [ho,ha])
  rw [hw'] at hlim
  apply hn.not_ge
  nlinarith only [Nat.mul_le_mul_left v hlim, Nat.mul_le_mul_right m (Nat.mul_div_le n v)]

end J2.RationalMinors
