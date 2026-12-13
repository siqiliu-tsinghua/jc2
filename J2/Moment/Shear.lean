module

public import J2.Moment.Estimate
public import J2.Approx.Root
public import J2.Residue.Directional

/-! # A common translation from equality in one moment estimate -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q : Plane K} {E F m i k : ℕ} {c : ℤ}
  {a G : Polynomial K}

theorem border_move (P : Plane K) (h : G.eval 0 = 0) :
    border (move G P) = border P := by
  simp [move,border_subst,moveY,border_along,h]

theorem move_comp (P : Plane K) (k : ℕ) (z : K) (G : Polynomial K) :
    subst (x K) (shiftY k z) (move G P) = move (G-Polynomial.C z*Polynomial.X^k) P := by
  have hs : subst (x K) (shiftY k z) (along G) = along G := by
    induction G using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | monomial i d => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [move,move,subst_subst,subst_x,moveY,map_sub,hs,subst_y]
  simp [moveY,shiftY,sub_sub_eq_add_sub]

theorem ascend (h : Bound (inward k 1) P (-((k:ℤ)*m))) (z : K)
    (he : Bound (inward 1 1) (center z (reindex (inward k 1) (-((k:ℤ)*m)) 1 P))
      (-(m:ℤ))) :
    Bound (inward (↑(k+1:ℕ)) 1) (subst (x K) (shiftY k z) P) (-(↑(k+1:ℕ)*(m:ℤ))) := by
  rw [← reindex_shear (l := k) (by simp [inward])] at he
  have hb := h.subst (bound_x _ _) (bound_shiftY (n := k) (w := inward k 1) (by simp [inward]) z)
  intro d hd
  have hh := hb _ hd
  rw [wt_inward,one_mul] at hh
  let u := ((d 0:ℤ)+(k:ℤ)*d 1-k*m).toNat
  have hu : -(d 0:ℤ)+u-(k:ℤ)*d 1 = -((k:ℤ)*m) := by unfold u; omega
  have hm := hb.dir_entry (i := d 0) (j := d 1) (u := u) (by decide) (by
    linear_combination hu)
  unfold entry at hm
  rw [idx_eta] at hm
  have ht := he _ (mem_support_iff.mpr (hm.trans_ne (mem_support_iff.mp hd)))
  rw [wt_inward,idx_left,idx_right] at ht
  rw [wt_inward,Nat.cast_add,Nat.cast_one]
  linear_combination ht + hu

theorem Power.moved (h : Power P Q E F c) (G : Polynomial K) :
    Power (move G P) (move G Q) E F c := by
  obtain ⟨U,d,p,hd,rfl,hs⟩ := h
  refine ⟨_,_,p,?_,rfl,hs.map _⟩
  simpa only [map_pow,move] using map_dvd (move G) hd

variable [CharZero K] [IsAlgClosed K]

theorem Mark.first (h : Mark P Q m a) (hm : 0 < m) (hp : border P = Polynomial.X^m)
    (hj : Power P Q E F c) (hc : c*m ≤ E) (he : 0 < E)
    (hi : a.coeff i ≠ 0) (hh : ((E:ℤ)+i-F)*m = E) : Bound (inward 1 1) P (-(m:ℤ)) := by
  obtain ⟨B,R,hR,hB,hcR⟩ := (h.poly hp).jet hm (N := i+2*E+1) (by omega)
  exact sharp hR hm (hB.trans hp) (i := i) (by omega) ((hcR i (by omega)).trans_ne hi) hj hc he hh

theorem Mark.raise (h : Mark P Q m a) (hm : 0 < m) (hp : border P = Polynomial.X^m)
    (hj : Power P Q E F c) (hc : c*m ≤ E) (hi : a.coeff i ≠ 0)
    (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (hl : k*m < E)
    (hw : Bound (inward k 1) P (-((k:ℤ)*m))) :
    ∃ z : K, Bound (inward (↑(k+1:ℕ)) 1) (subst (x K) (shiftY k z) P)
      (-(↑(k+1:ℕ)*(m:ℤ))) := by
  let t := 1*i+k*(m-1)
  let N := t+2*(1*E-k*m)+1
  obtain ⟨B,R,hR,hB,hcR⟩ := (h.poly hp).jet hm (N := k*m+N) (by unfold N; omega)
  have h' := hR.zoom hm (hB.trans hp) hk (by decide : 0 < 1) hw (l := N) (by omega)
  have hr : entry (Residue.zoom k 1 R) t (m-1) ≠ 0 := by
    unfold t
    rw [entry_zoom _ (by decide),hcR i (by unfold N t; omega)]
    exact hi
  have hle : k*m ≤ 1*E := by omega
  have hj' := hj.change (by simpa using less_count hc hm) hle hw
  have hc' := shift_excess hc hle
  obtain ⟨z,l,U,W,ht,hm',_,hu,he,hw'⟩ := h'.pole hm (by unfold N; omega : t < N) hr
  have hcs := less_count hc' hm'
  have hjs := hj'.centered z
  have hN : t+2*(1*E-k*m) < N := by unfold N; omega
  have hwt := weight hu ht he hN hw' hjs hcs
  have heq : ((↑(1*E-k*m:ℕ):ℤ)+↑t-↑(1*F:ℕ))*m = ↑(1*E-k*m:ℕ) := by
    unfold t
    rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
      Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,Nat.cast_mul]
    linear_combination hh
  have hpos : 0 < 1*E-k*m := by omega
  have htpos := pos_of_mul_pos_left (heq.symm ▸ Int.natCast_pos.mpr hpos) (Int.natCast_nonneg m)
  have heql : l = m := hm'.antisymm (Int.ofNat_le.mp
    (le_of_mul_le_mul_left (heq.le.trans hwt) htpos))
  cases heql
  exact ⟨z,ascend hw z (sharp hu ht he hN hw' hjs hcs hpos heq)⟩

theorem Mark.translate (h : Mark P Q m a) (hm : 0 < m) (hp : border P = Polynomial.X^m)
    (hj : Power P Q E F c) (hc : c*m ≤ E) (hi : a.coeff i ≠ 0)
    (hh : ((E:ℤ)+i-F)*m = E) (hk : 0 < k) (hl : k*m ≤ E) :
    ∃ G : Polynomial K, G.eval 0 = 0 ∧ Bound (inward k 1) (move G P) (-((k:ℤ)*m)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul] at hl
    by_cases he : k = 0
    · subst k
      refine ⟨0,by simp,?_⟩
      simpa [move,moveY] using h.first hm hp hj hc (by omega) hi hh
    obtain ⟨G,hG,hw⟩ := ih (by omega) (by omega)
    obtain ⟨z,hz⟩ := (h.shift hm G).raise hm ((border_move _ hG).trans hp)
      (hj.moved G) hc hi hh (by omega) (by omega) hw
    rw [move_comp] at hz
    exact ⟨_,by simp [hG,he],hz⟩

end J2.Moment
