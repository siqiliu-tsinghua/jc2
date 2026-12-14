module

public import J2.Poles.CappedFace
public import J2.Residue.TiltedMoment

/-! # Vanishing of the first polynomial moments with a horizontal degree bound -/

@[expose] public section
noncomputable section
namespace J2.Poles
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R S : Plane K}
    {m n E F G H γ t p u i j d l D : ℕ} {c : ℤ}

theorem capped_inward (cap : Bound (axis 0) P E) (hp : Level (dir p 1) P m)
    (he : D + p*E = m) : Bound (inward 1 1) (reindex (dir p 1) m 1 P) (-(D:ℤ)) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  have hu := cap _ hv
  have hw := hp _ hv
  rw [wt_axis] at hu
  rw [dir_one,mul_one] at hw
  rw [wt_inward,idx_left,idx_right,one_mul,one_mul,Int.toNat_of_nonneg (sub_nonneg.mpr hw),
    wt_dir,mul_one,neg_le_neg_iff]
  have he' : (D:ℤ) + p*E = m := by exact_mod_cast he
  linear_combination he' + (p:ℤ)*hu

private theorem moment_indices (hm : 0 < m) (hE : E+G = m*γ) (hF : F+H = n*γ)
    (hi : F < i+E) (he : D+p*E = m) (hu : u+1 = p*γ)
    (hd : i+d+(m-1)*γ = (j+n)*γ) (hl : l+u*j = p*d+u*(m-1)) :
    D+u*m = p*G ∧ l+D+p ≤ p*H+j+1 := by
  have h₁ : D+u*m = p*G := by
    apply Nat.add_left_cancel (n := p*E)
    rw [← mul_add,hE,mul_left_comm p,← hu,mul_add,mul_one,← he]
    ring
  refine ⟨h₁,?_⟩
  have h₂ : l+D+p+(p*i+p*E) = p*H+j+1+p*(F+1) := by
    have hd' : i+d+m*γ = j*γ+n*γ+γ := by
      rw [add_mul] at hd
      rw [show m*γ = (m-1)*γ+γ by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]]
      omega
    have hl' : l+u*j+u = p*d+u*m := by
      rw [hl,add_assoc,show u*(m-1)+u = u*m by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]]
    zify at hl' hd' he hF hu ⊢
    linear_combination hl' + (p:ℤ)*hd' + he - (p:ℤ)*hF - ((j:ℤ)+1-m)*hu
  have h₃ := Nat.mul_le_mul_left p (show F+1 ≤ i+E from hi)
  rw [mul_add p i] at h₃
  omega

/-- For every moment of order at most t−2, its global residue has
x-degree at most F−E. Here m = t E and the x-degree of P is at most E. -/
theorem OuterOrders.capped_moment [CharZero K] [IsAlgClosed K]
    (h : OuterOrders P m E) (cap : Bound (axis 0) P E) (hm : m = t*E)
    (ht : Table P Q R m n γ) (hs : Source P Q E F c)
    (hg : 0 < γ) (hE : E+G = m*γ) (hF : F+H = n*γ)
    (hc : 1 ≤ c) (hc' : c ≤ (E:ℤ)+F) (hG : (γ:ℤ)-c ≤ G)
    (hq : Table P (y K^j*Q) S m (j+n) γ)
    (hj : j+1 < t) (hi : F < i+E) : entry S i (m-1) = 0 := by
  have he := h.ep
  have htm : t ≤ m := (Nat.le_mul_of_pos_right _ he).trans_eq hm.symm
  have h₀ : 0 < m := by omega
  obtain ⟨p,hp,hpt,hb,hr⟩ : ∃ p : ℕ, 0 < p ∧ p ≤ t ∧ Level (dir p 1) P m ∧
      (p = t ∨ (faceCol (dir p 1) m P).rootMultiplicity 0 + p*E = m ∧
       ∀ z : K, z ≠ 0 → (faceCol (dir p 1) m P).rootMultiplicity z ≤ E) := by
    rcases h.capped_face cap hg hm ht.first with hb|⟨p,hp,hpt,hb,hr⟩
    · exact ⟨t,by omega,le_rfl,hb,.inl rfl⟩
    exact ⟨p,hp,hpt.le,hb,.inr hr⟩
  by_contra hn
  have hd₀ := hq.numerator _ (mem_support_iff.mpr hn)
  change wt _ (idx i (m-1)) ≤ _ at hd₀
  rw [wt_dir,idx_left,idx_right,mul_one,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul] at hd₀
  let d := (j+n)*γ-(i+(m-1)*γ)
  have hd : i+d+(m-1)*γ = (j+n)*γ := by unfold d; omega
  let u := p*γ-1
  have hu : u+1 = p*γ := Nat.sub_add_cancel (Nat.mul_pos hp hg)
  let D := m-p*E
  have hD : D+p*E = m := Nat.sub_add_cancel ((Nat.mul_le_mul_right E hpt).trans_eq hm.symm)
  let l := p*d+u*(m-1)-u*j
  have hl : l+u*j = p*d+u*(m-1) :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left u (show j ≤ m-1 by omega)).trans
      (Nat.le_add_left _ _))
  obtain ⟨h₁,h₂⟩ := moment_indices h₀ hE hF hi hD hu hd hl
  obtain ⟨W,hW,hW'⟩ := ht.tilt_moment hq hp hb hu hn hd hl (l+2*D+1)
  obtain ⟨hw,hw'⟩ := Residue.tilt ht.first (a := 1) (b := p) (by simpa using hb) hu
  have hs' := (ht.source hs hc' hE hF).change hG (by omega : u*m ≤ p*G) hw
  rw [hw',Nat.cast_one,mul_one,show p*G-u*m = D by omega] at hs'
  apply hW'
  apply hW.small_moment h₀ (by omega) hs' _ (capped_inward cap hb hD) _ he
    (hD.trans hm) hj hp h₂
  · have hu' : (u:ℤ)+1 = p*γ := by exact_mod_cast hu
    have hc₀ : (1:ℤ) ≤ p := by omega
    linear_combination (p:ℤ)*hc + hc₀ - hu'
  unfold Level at hb
  rw [dir_one,mul_one] at hb
  rw [hb.border_reindex]
  exact hr.imp_right (fun ⟨hz,hr'⟩ => ⟨Nat.add_right_cancel (hz.trans hD.symm),hr'⟩)

end J2.Poles
