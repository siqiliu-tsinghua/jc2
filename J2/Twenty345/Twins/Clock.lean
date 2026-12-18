module

public import J2.Twenty345.Twins.Read

/-! # The clock with its complementary factors retained to first order -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {j : ι} {R : Type*} [CommRing R] {φ : A →+* R}
    {α : A}

theorem unit_outside (ht : t = fibre s (red x) z) (ha : residue A a = z) :
    IsUnit ((sites (s \ t) x).eval a) := by
  rw [← residue_ne_zero_iff_isUnit,← eval_map_apply,sites_map,ha,sites,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
  rw [eval_sub,eval_X,eval_C,sub_ne_zero]
  rw [Finset.mem_sdiff] at hj
  exact fun e => hj.2 (ht.symm ▸ mem_fibre.mpr ⟨hj.1,e.symm⟩)

theorem clock_exact (p : Patch s x m u) (h : Zoom t x y a d)
    (hs : ∃ v, IsUnit v ∧ u = d^(t.card-1)*v)
    (ht : t ⊆ s) :
    ∃ V : Polynomial A, ∃ v : A, ConstantUnit V ∧ IsUnit v ∧
      ∀ k ∈ t, (sign m k : A)*gap t y k * (sites (s \ t) x).eval (x k) = v*V.eval (x k) := by
  obtain ⟨V,hV,hv⟩ := p.clock
  obtain ⟨v,hu,he⟩ := hs
  refine ⟨V,v,hV,hu,fun k hk => ?_⟩
  have hh := hv k (ht hk)
  rw [gap_subset x ht hk,gap_affine hk x y a d h.scale,he] at hh
  apply mul_left_cancel₀ (pow_ne_zero (t.card-1) h.ne)
  linear_combination hh

theorem clock_first (p : Patch s x m u) (h : Zoom t x y a d)
    (hs : ∃ v, IsUnit v ∧ u = d^(t.card-1)*v)
    (ht : t = fibre s (red x) z) (ha : residue A a = z)
    (hu : Log (sites (s \ t) x) a α) (f : First φ d) :
    ∃ v : R, IsUnit v ∧ ∀ k ∈ t,
      (sign m k:R)*gap t (φ ∘ y) k = v*(1-φ d*φ α*(φ ∘ y) k) := by
  obtain ⟨V,v,hV,hv,he⟩ := clock_exact p h hs (ht.symm ▸ fibre_sub _ _ _)
  obtain ⟨b,hb⟩ := ((unit_outside ht ha).map φ).exists_right_inv
  refine ⟨φ v*φ (V.eval a)*b,((hv.map φ).mul ((hV.unit _).map φ)).mul
    (IsUnit.of_mul_eq_one _ ((mul_comm ..).trans hb)),fun k hk => ?_⟩
  have hh := congrArg φ (he k hk)
  rw [map_mul,map_mul,map_intCast,gap_map,map_mul,h.scale k hk,f.expand hu,
    f.expand (Log.zero hV _),map_zero,mul_zero,zero_mul,add_zero,mul_one] at hh
  rw [Function.comp_apply,← hh]
  generalize (sign m k:R)*gap t (φ ∘ y) k = c
  generalize φ ((sites (s \ t) x).eval a) = r at *
  have ha' : (φ d*φ α*φ (y k))^2 = 0 := by rw [mul_pow,mul_pow,f.nil,zero_mul,zero_mul]
  rw [show c*(r*(1+φ d*φ α*φ (y k)))*b*(1-φ d*φ α*φ (y k)) =
    c*(r*b)*(1-(φ d*φ α*φ (y k))^2) by ring,hb,ha',sub_zero,mul_one,mul_one]

end J2.Twenty345.Twins
