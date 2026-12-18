module

public import J2.Seven360.Cubic.Clear
public import J2.SevenPair.Correction

/-! # The sixth residue and the first four numerator moments -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Cubic

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

variable {v c γ u o : ℕ} {G : Plane K}


open SevenPair TwoTwentyEight Moment

variable {D₀ E₀ A₀ B₀ : Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem upgrade (hp : (border P).Monic) (hd : (border P).natDegree = m) (hm : 0 < m)
    (hi : i < 300) (hv : AtIndex P Q m 300 i a) : AtIndex P Q m 400 i a := by
  obtain ⟨B,R,p,rfl⟩ := hv
  obtain ⟨D,S,hD,hb⟩ := Residue.prepared hp hd hm (by decide : 0 < 400) Q
  have hB := p.border_of_degree (by decide) hp hd one_ne_zero (by simp)
  have t : Piece P Q D S m 300 := by
    obtain ⟨V,H,Z,T,hc,hp,hq⟩ := hD.data
    exact ⟨hD.monic,hD.low,V,H,x K^100*Z,x K^100*T,hc,by rwa [← mul_assoc (x K^300),← pow_add],
      by rwa [← mul_assoc (x K^300),← pow_add]⟩
  exact ⟨D,S,hD,sub_eq_zero.mp (by rw [← entry_sub]; exact x_dvd_entry (t.unique p (hb.trans hB.symm)) hi _)⟩

theorem OpenRows.pole (c : OpenRows P Q A₀ B₀) (h : Twins P Q f J n)
    (hn' : n ≤ 18) (ht : AtIndex P Q (3*n) 300 6 0) :
    0 = entry (center 1 B₀) 6 5+entry (center 0 B₀) 6 5 := by
  have hn := h.pos
  have hm : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hd' : (border P).natDegree = 3*n := by rw [h.first,natDegree_pow,h.degree]
  obtain ⟨S,U,_,m⟩ := preparation hm hd' (by omega) (by decide : 0 < 400)
  obtain ⟨V,L,hv,ha,hb⟩ := m.proper_at (k := 11) (by omega) both_monic (h.quietB hn' m)
    c.divB (upgrade hm hd' (by omega) (by decide) ht) (by decide) (by decide)
  obtain ⟨F,hF⟩ := both_dvd (k := 40) (fun _ _ e => (c.local_bounds h e).2)
    (i := 6) (l := 5) (by decide)
  have e₀ : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
  have e₁ : EndPoint (1:K) 1 := .inr ⟨rfl,rfl⟩
  have hf : V = span K^5*(F-span K*coeffX L 6) := by
    rw [hb,coeffX_sub,hF,both,coeffX_vertical_mul,pow_succ (span K) 5,mul_sub,mul_assoc]
  rw [hf] at hv ha
  refine ha.symm.trans ?_
  rw [fifth_slope hv,e₁.value hF,e₀.value hF]
  norm_num [span,sub_eq_add_neg]

theorem OpenRows.proper (c : OpenRows P Q A₀ B₀) (h : Twins P Q f J n)
    (hn' : n ≤ 18) (hl : AtIndex Q (y K^j*P^2) (5*n) 300 4 0) :
    ∃ L : Polynomial K, (X^j*coeffX A₀ 4-span K^6*L).natDegree ≤ 10 := by
  have hn := h.pos
  have hm : (border Q).Monic := by rw [h.second]; exact h.monic.pow _
  have hd' : (border Q).natDegree = 5*n := by rw [h.second,natDegree_pow,h.degree]
  obtain ⟨S,U,_,m⟩ := preparation hm hd' (by omega) (by decide : 0 < 400)
  have hq : Quiet S (U*(both K*(y K^j*P^2))) (5*n) 6 := by
    intro L T ht i hi
    rw [show L*(U*(both K*(y K^j*P^2))) = L*y K^j*(U*(both K*P^2)) by ring] at ht ⊢
    exact h.quietA hn' m (L*y K^j) T ht i hi
  have hd : x K^6 ∣ both K*(y K^j*P^2)-Q*(y K^j*A₀) := by
    rw [show both K*(y K^j*P^2)-Q*(y K^j*A₀) = y K^j*(both K*P^2-Q*A₀) by ring]
    exact dvd_mul_of_dvd_right c.divA _
  obtain ⟨V,L,hv,ha,hb⟩ := m.proper_at (k := 11) (by omega) both_monic hq hd
    (upgrade hm hd' (by omega) (by decide) hl) (by decide) (by decide)
  rw [coeffX_sub,both,coeffX_vertical_mul,← vertical_X,← map_pow,coeffX_vertical_mul] at hb
  refine ⟨coeffX L 4,?_⟩
  rw [← hb]
  by_contra hn
  have ht : V.natDegree = 11 := by omega
  apply leadingCoeff_ne_zero.mpr (show V ≠ 0 by rintro rfl; simp at ht)
  rw [← coeff_natDegree,ht,ha]

end Cubic

end J2.Seven360
