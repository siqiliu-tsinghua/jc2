module

public import J2.Orbit360.CubicMean
public import J2.Orbit360.Window

/-! # Equations for the four central rows -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F f D : K[X]}
    {J γ δ ρ η a b c s z : K} {u : Finset K} {v : K → K}
    {i j k l m n p q r : ℕ}
open ClockReduction
open scoped Classical

structure Profile (E G U L A : Plane K) (J : K) (F D : K[X]) : Prop
    extends Core E G U L A J where
  firstColumn : ∀ n, entry E n 0 = (F^3).coeff n
  secondColumn : ∀ n, entry G n 0 = (F^4).coeff n
  variation : ∀ n, entry E n 1 = (mean F D).coeff n
  short : D.coeff 4 = 0
  diagonal : ∀ n ≤ 3, entry (G^3) n n = entry (E^4) n n

theorem column (hp : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) P (-(m:ℤ)))
    (he : coeffX P i = X^l*F) (hl : m = 3*i+l) (n : ℕ) :
    entry (ang 1 3 m P) n i = F.coeff n := by
  rw [ang_read hp (by decide) (j := n+l) (by omega),← coeffX_coeff,he,coeff_X_pow_mul]

theorem diagonal (hp : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) P (-(↑(12:ℕ):ℤ)))
    (hq : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) Q (-(↑(16:ℕ):ℤ)))
    (hd : x K^4 ∣ Q^3-P^4) (n : ℕ) (hn : n ≤ 3) :
    entry (ang 1 3 16 Q ^ 3) n n = entry (ang 1 3 12 P ^ 4) n n := by
  have h₁ : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) (P^4) (-(↑(4*12:ℕ):ℤ)) := by
    rw [Nat.cast_mul,← mul_neg]; exact hp.pow _
  have h₂ : Bound (inward (↑(1:ℕ)) (↑(3:ℕ))) (Q^3) (-(↑(3*16:ℕ):ℤ)) := by
    rw [Nat.cast_mul,← mul_neg]; exact hq.pow _
  rw [← ang_power hp,← ang_power hq,ang_read h₁ (by decide) (j := 48-2*n) (by omega),
    ang_read h₂ (by decide) (j := 48-2*n) (by omega)]
  rw [← sub_eq_zero,← entry_sub]
  exact x_dvd_entry hd (by omega) _

theorem Octic.profile [CharZero K] [IsAlgClosed K] (h : Octic P Q f J γ δ)
    (hm : Mixed f) (hs : Satellites f u) (hd : x K^4 ∣ Q^3-P^4) :
    ∃ U L A D v, Profile (ang 1 3 12 P) (ang 1 3 16 Q) U L A J (sites u id) D ∧
      Voices u J v U := by
  obtain ⟨U,L,A,v,hc,hv⟩ := h.voices hm hs
  obtain ⟨D,hD,he⟩ := h.mean hm hs
  obtain ⟨ht,_⟩ := h.central hm
  refine ⟨U,L,A,D,v,⟨hc,column (l := 12) ht.first ?_ rfl,column (l := 16) ht.second ?_ rfl,
    column ht.first he rfl,coeff_eq_zero_of_natDegree_lt (by omega),
    diagonal ht.first ht.second hd⟩,hv⟩
  · rw [coeffX_zero,h.first,hs.factor,mul_pow,← pow_mul]
  rw [coeffX_zero,h.second,hs.factor,mul_pow,← pow_mul]

end J2.Orbit360
