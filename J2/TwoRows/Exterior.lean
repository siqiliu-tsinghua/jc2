module

public import J2.TwoRows.Half

/-! # Reading a nonzero second determinant from an exterior level -/

@[expose] public section
noncomputable section
namespace J2.TwoRows
open Polynomial Residue Moment Minors

variable {K : Type*} [Field K] {P Q R S D : Plane K} {T : ℕ → Plane K}
    {f g u L : K[X]} {i j m n d k γ : ℕ} {a : K}
variable {M : ℕ → K[X]} {z : K} {E F N p q : ℕ} {c : ℤ}
variable {r s u : ℕ}

theorem Hit.level (h : Hit P Q m i) (t : Residue.Table P Q R m n γ) (hm : 0 < m)
    (hγ : 0 < γ) (hs : Source (invert γ m P) (invert γ n Q) E F c)
    (hc : c*m ≤ E) (hk : k+(m-1)*γ = n*γ) (hi : i+j = 2*k+2*γ)
    (hr : Level (dir r s) P m) (he : u+s = r*γ) (hp : 0 < r) (hu : u*m ≤ r*E)
    (N : ℕ) :
    let U := reindex (dir r s) (m*(s:ℤ)) 1 P
    let V := zoom u r (invert γ n Q)
    Source U V (r*E-u*m) (r*F) (r*c-u) ∧
    ∃ l M, Minors.Table U V U m N 1 M ∧
      r*j+2*(u*(m-1)) = l+2*u ∧
      (block M (Fin.val : Fin 2 → ℕ) Fin.val).det.coeff l ≠ 0 := by
  intro U V
  obtain ⟨hw,hv⟩ := Residue.tilt t.first hr he
  have hs' := hs.change (by simpa using less_count hc hm) hu hw
  rw [hv] at hs'
  choose T hT using MomentOrder.moment_table t hm hγ
  have hb (a : Fin 2) : a.val ≤ 1 := by omega
  have hx : (∑ a : Fin 2, a.val)+(∑ a : Fin 2, a.val) = 2 := by decide
  obtain ⟨l,M,hM,hl,hd⟩ := Minors.outside t hT hk hr he hp hb hb
    (i := i) (j := j) (by rwa [hx]) (h.read hT) N
  rw [hx,mul_comm u 2] at hl
  exact ⟨hs',_,_,hM,hl,hd⟩

/-- Translate the full inward step of one half of the mass back to a horizontal bound. -/
theorem width (h : Level (dir 1 1) P (m+m))
    (hb : Bound (inward 1 1) (center z (reindex (dir 1 1) (↑(m+m:ℕ)) 1 P)) (-(m:ℤ))) :
    Bound (axis 0) (tilt z P) m := by
  rw [← reindex_shear (l := 1) (by simp)] at hb
  have hh : Bound (dir 1 1) (tilt z P) (↑(m+m:ℕ)) := by simpa [Level] using h.tilt (by decide) z
  intro d hd
  have ht := hh _ hd
  rw [wt_dir] at ht
  let v := (↑(m+m:ℕ)-((d 0:ℤ)+d 1)).toNat
  have hu : (d 0:ℤ)+v+d 1*1 = ↑(m+m:ℕ) := by unfold v; omega
  have hm := hh.reindex_entry hu
  unfold entry at hm
  rw [idx_eta] at hm
  have he := hb _ (MvPolynomial.mem_support_iff.mpr (hm.trans_ne (MvPolynomial.mem_support_iff.mp hd)))
  rw [wt_inward,idx_left,idx_right] at he
  rw [wt_axis]
  omega

end J2.TwoRows
