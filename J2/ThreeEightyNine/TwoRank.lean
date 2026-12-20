module

public import J2.ThreeEightyNine.TwoPrepare

/-! # Three shifted zero moments on the first variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K} {d e : K} {M F L H : K[X]} {B D : Plane K} {l r : ℕ}

variable {W : K[X]}

theorem Twin.cross (g : Twin P Q R T f J A 3) (hf : Mother f F L W u)
    (hs : Sides P A c e) (hm : Covers P M) (hi : i ≤ 2)
    (hG : Prepared A c e 2 G (F*(X-C b))) (hc : Covered M 2 G)
    (hB : Prepared A c e i B H) (hd : F ∣ H) :
    row T 4 (F*(X-C b)*H) = 0 ∧ row T 4 (F*(X-C b)*H*X) = 0 := by
  obtain ⟨U,V,ht⟩ := hG.jet
  obtain ⟨S,Z,hr⟩ := hB.jet
  have ha := hG.raised.mul hB.raised
  have hb := hc.right hB.order
  have hh : F ∣ F*(X-C b)*S+U*H :=
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right hd _)
  constructor
  · have hw := (ht.mul hr).first g (l:=723+(2+i)) (by omega) (g.row_base hf hh)
    exact g.vanish₃ hs hm hw (by omega) hb (ha.low (by omega))
  have hw := ((ht.mul hr).mul (jet_y K)).first g (l:=723+(2+i+1)) (by omega)
    (g.row_base hf (by rw [mul_zero,zero_add]; exact dvd_mul_of_dvd_left hh _))
  exact g.vanish₃ hs hm hw (by omega)
    (hb.right (by simp [zoom] : x K^1 ∣ zoom 1 1 (y K)))
    ((ha.right _).low (by omega))

theorem Three.shifted (g : Three P Q R T f J 2 3) (hf : Mother f F L W u) :
    ∃ b : K, ∀ j : ℕ, j < 3 → row T 4 (F^2*(X-C b)*X^j) = 0 := by
  obtain ⟨A,h⟩ := g.twin (.inl rfl)
  obtain ⟨c,e,hs⟩ := h.sides
  obtain ⟨M,hM,hd,hm⟩ := h.cover
  obtain ⟨w,D,hl,he⟩ := h.divide hf hs hm hM hd
  obtain ⟨G,hG,hc⟩ := prepare_quartic hd hl he A
  obtain ⟨B,hB⟩ := prepare_cubic A c e hf.cubic hf.three
  obtain ⟨h₀,h₁⟩ := h.cross hf hs hm (by decide : 1 ≤ 2) hG hc hB (dvd_refl _)
  have h₂ := (h.cross hf hs hm (by decide : 2 ≤ 2) hG hc hG (dvd_mul_right _ _)).2
  refine ⟨w,?_⟩
  intro j hj
  interval_cases j
  · convert h₀ using 2; ring
  · convert h₁ using 2; ring
  rw [show F^2*(X-C w)*X^2 = F*(X-C w)*(F*(X-C w))*X + C w*(F*(X-C w)*F*X) by ring,
    map_add,← smul_eq_C_mul,map_smul,h₁,h₂,smul_zero,zero_add]

end J2.ThreeEightyNine.Eights
