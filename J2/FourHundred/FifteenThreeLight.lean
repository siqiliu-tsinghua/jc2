module

public import J2.MomentLimit.Proportion
public import J2.Residue.Slope
public import J2.Local.Child

/-! # The double light root cannot split before height five halves -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}


omit [CharZero K] [IsAlgClosed K] in
theorem light_option {a b n : ℕ} (ha : 2*b < a) (hb : 0 < b) (hle : b ≤ 6)
    (hc : a.Coprime b) (hl : a*6 < b*15) (hn : 0 < n) (hi : n < 6)
    (ho : b*n ≤ 6 ∨ n ≡ 6 [MOD b])
    (hd : b*15-a*6 ∣ (a-b*2)*n) : a = 7 ∧ b = 3 ∧ n = 3 := by
  have h : ∀ i : Fin 15, ∀ j : Fin 7, ∀ l : Fin 6,
      2*j.val < i.val → 0 < j.val → i.val.Coprime j.val → i.val*6 < j.val*15 →
      0 < l.val → (j.val*l.val ≤ 6 ∨ l.val ≡ 6 [MOD j.val]) →
      j.val*15-i.val*6 ∣ (i.val-j.val*2)*l.val → i.val = 7 ∧ j.val = 3 ∧ l.val = 3 :=
    by decide +kernel
  exact h ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨n,hi⟩ ha hb hc hl hn ho hd

omit [IsAlgClosed K] in
theorem no_seven (hp : Starts P 6) (hq : Starts Q 10)
    (hj : localJac 15 25 P Q = x K^38*T) (hn : (border T).eval 0 ≠ 0)
    (h : Split P P (front P 6 7 3) 1 1 6 7 3) (hw : Bound (inward 7 3) P (-42))
    (hz : (col (front P 6 7 3)).rootMultiplicity z = 3) : False := by
  have he : z = 0 := by
    by_contra e
    have hh := ((h.column_gaps (by decide)).order_bound e).trans_eq (h.degree (by decide))
    rw [hz] at hh
    omega
  subst z
  have hf : Layer 7 3 15 P 3 (col (front P 6 7 3)) := layer_of_top (hp.top hw) 15
  obtain ⟨A,g,hg⟩ := layer_exists 7 3 25 hq.nonzero
  have hv := hg.top.bound _ hq.mem
  rw [wt_inward,idx_left,idx_right] at hv
  have hA : 5 ≤ A := by omega
  have hg' := hg.ne (by decide)
  have hr : RowRel 3 A (col (front P 6 7 3)) g := by
    apply hf.rel hg (GD.unit_layer (by decide : 0 < 7) (by decide : 0 < 3) hn hj)
    norm_num
    omega
  have hd := h.degree (by decide)
  have hd' : 0 < (col (front P 6 7 3)).natDegree := by omega
  have hh := hr.degrees (by decide) (ne_zero_of_natDegree_gt hd') hg' hd'
  obtain ⟨d,hd₀,hde⟩ := profile_hit (i:=1) (k:=g.natDegree)
    (P:=face (inward 7 3) (A-3*25) Q)
    (by rw [hg.row,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hg')
  have hx := (mem_face_iff.mp hd₀).2
  rw [wt_inward,hde] at hx
  rw [hd] at hh
  norm_num at hh hx
  have hB : A = 5 := by omega
  have ho := hr.orders (by decide) (ne_zero_of_natDegree_gt hd') hg' hd' 0
  rw [hz,hB] at ho
  have hgo : g.natTrailingDegree = 5 := by rw [← row_order_zero]; omega
  have hu : g.coeff 5 ≠ 0 := hgo ▸ coeff_natTrailingDegree_ne_zero.mpr hg'
  rw [← hg.row] at hu
  obtain ⟨u,h₁,h₂⟩ := profile_hit (i:=1) hu
  have h₃ := (mem_face_iff.mp h₁).2
  rw [wt_inward,h₂] at h₃
  omega

theorem max_depth (hp : Starts P 6) (hq : Starts Q 10)
    (hj : localJac 15 25 P Q = MvPolynomial.C J*x K^38) (hn : J ≠ 0) :
    ∃ U, Shifts 1 1 15 6 P P U U ∧ Starts U 6 ∧ Bound (inward 5 2) U (-30) := by
  have e : localJac (↑(15:ℕ)) (↑(25:ℕ)) P Q = x K^(15+25-2)*MvPolynomial.C J :=
    hj.trans (mul_comm _ _)
  suffices ∃ U, Shifts 1 1 15 6 P P U U ∧ Starts U 6 ∧
      Bound (inward (↑(15:ℕ)) (↑(6:ℕ))) U (-((↑(15:ℕ):ℤ)*↑(6:ℕ))) by
    obtain ⟨U,path,g,hb⟩ := this
    exact ⟨_,path,g,weaken (a:=15) (b:=6) (u:=5) (v:=2) (k:=6) hb (by decide) (by decide)⟩
  apply GD.unit_until_of (E:=15) (F:=25) (c:=2) hp (by decide) (by decide) e (by simpa) le_rfl
  intro U V T a b hu hv hj' hn' hs hw ha hb hco cut hgt z hz hle hdv
  have hq' : Starts V 10 := ⟨by rw [hv]; exact hq.ne,by rw [hv]; exact hq.ord⟩
  obtain ⟨rfl,rfl,hz'⟩ := light_option (by omega) hb (hs.width ha hb hco) hco cut hz hle
    (hs.root_options hco hb z) hdv
  exact no_seven hu hq' hj' hn' hs hw hz'

end J2.FourHundred.FifteenThree
