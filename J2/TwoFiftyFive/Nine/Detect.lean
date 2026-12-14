module

public import J2.TwoFiftyFive.Nine.Taylor

/-! # Nonvanishing of the five-coefficient test over either residue shape -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

open IsLocalRing Ninefold

theorem test_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (U : Polynomial R) :
    test (U.map φ) = φ (test U) := by
  simp only [test,obstruction,minor,cubic,Moment.hankel,Moment.skew,
    coeff_map,map_mul,map_sub,map_add,map_pow,map_ofNat]

variable {A : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [CharP (ResidueField A) 11] {U F G : Polynomial A}

theorem first_shape (h : Ninefold.Root U F G) (hf : F.map (residue A) = eight 1) :
    test U ≠ 0 := by
  intro hz
  have ht := congrArg (residue A) hz
  rw [← test_map,test,map_zero] at ht
  have he {i : ℕ} (hi : i < 10) := (h.map (residue A)).eight hf hi
  rw [he (by decide : 5 < 10),he (by decide : 6 < 10),he (by decide : 7 < 10),
    he (by decide : 8 < 10),he (by decide : 9 < 10)] at ht
  norm_num [kEight,obstruction,Moment.hankel,Moment.skew,cubic,minor] at ht
  grind only

theorem second_shape [CharZero A] (h : Ninefold.Root U F G) (hm : Model F G)
    (hl : F.coeff 1 = 10) (hf : F.map (residue A) = five 1) : test U ≠ 0 := by
  have he (i : ℕ) (hi : i < 22) : residue A (U.coeff i) = (kFive i:ResidueField A) := by
    rw [← coeff_map]
    exact (h.map (residue A)).five hf hi
  have hn : U.coeff 6*Moment.hankel (U.coeff 6) (U.coeff 7) (U.coeff 8) ≠ 0 := by
    intro heq
    have hh := congrArg (residue A) heq
    simp only [Moment.hankel,map_mul,map_sub,map_zero] at hh
    rw [he 6 (by decide),he 7 (by decide),he 8 (by decide)] at hh
    norm_num [kFive] at hh
    grind only
  intro ht
  obtain ⟨E,z,t,hz⟩ := deviation he
  obtain ⟨h₁,h₂⟩ := hz.initial h.first (h.linear hl)
  obtain ⟨hs,hc⟩ := h.gaps hm
  obtain ⟨hv,hw⟩ := full_rank h₁ h₂
    (fun i hi hj => hz.square_row hi hj (hs i hi hj))
    (fun i hi hj => hz.cube_row hi hj (hc i hi hj))
    (variation_row hz ((mul_eq_zero.mp ht).resolve_left hn))
  rcases hz.nonzero with ht|⟨i,hi,ht⟩
  · exact ht hv
  exact ht (hw i hi)

theorem detect [CharZero A] (h : Ninefold.Root U F G) (hm : Model F G)
    (hl : F.coeff 1 = 10) (hf : F.map (residue A) = eight 1 ∨ F.map (residue A) = five 1) :
    test U ≠ 0 := hf.elim (first_shape h) (second_shape h hm hl)

end J2.TwoFiftyFive.Nine
