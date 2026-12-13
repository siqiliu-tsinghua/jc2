module

public import J2.Good.Valuation
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! # A valuation over a specified root of an integral polynomial

The evaluation map modulo p has kernel containing that of evaluation at
the characteristic-zero point. The induced ideal in the ring generated
by that point is proper and can be dominated by a valuation ring.
-/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}

def Red (A : ValuationSubring K) (u : K) (y : ResidueField A) : Prop :=
  ∃ w : A, (w : K) = u ∧ residue A w = y

theorem over_root [CharZero K] {p a : ℕ} (hp : Nat.Prime p)
    {P : ℤ[X]} (hm : P.Monic) (hi : Irreducible P) {u : K} (hu : aeval u P = 0)
    (hr : aeval (a : ZMod p) P = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) p ∧ Red A u a := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let φ : ℤ[X] →+* K := (aeval u).toRingHom
  let ψ : ℤ[X] →+* ZMod p := (aeval (a : ZMod p)).toRingHom
  have hc : ∀ f : ℤ[X], φ f = 0 → ψ f = 0 := by
    have h : IsIntegral ℤ u := ⟨P,hm,hu⟩
    have hd := (minpoly.irreducible h).dvd_symm hi (minpoly.isIntegrallyClosed_dvd h hu)
    exact fun f hf => aeval_eq_zero_of_dvd_aeval_eq_zero
      (dvd_trans hd (minpoly.isIntegrallyClosed_dvd h (p := f) hf)) hr
  let I := Ideal.map φ.rangeRestrict (RingHom.ker ψ)
  have hn : I ≠ ⊤ := by
    intro hh
    have h₁ : (1 : φ.range) ∈ I := by rw [hh]; trivial
    obtain ⟨f,hf,he⟩ := (Ideal.mem_map_iff_of_surjective _
      φ.rangeRestrict_surjective).mp h₁
    have hφ : φ f = 1 := congrArg Subtype.val he
    have hψ : ψ f = 0 := hf
    have hz := hc (f-1) (by rw [map_sub,hφ,map_one,sub_self])
    rw [map_sub,hψ,map_one,sub_eq_zero] at hz
    exact (show (0:ZMod p) ≠ 1 by
      let : Fact p.Prime := ⟨hp⟩
      exact zero_ne_one) hz
  obtain ⟨A,hA,hI⟩ := Ideal.image_subset_nonunits_valuationSubring I hn
  have hv (f : ℤ[X]) (hf : ψ f = 0) : φ f ∈ A.nonunits :=
    hI ⟨φ.rangeRestrict f,Ideal.mem_map_of_mem _ (show f ∈ RingHom.ker ψ from hf),rfl⟩
  have hp' : (p : K) ∈ A.nonunits := by
    simpa only [map_natCast] using hv p (by rw [map_natCast,ZMod.natCast_self])
  have hx : u ∈ A := hA (show u ∈ φ.range from ⟨X,aeval_X _⟩)
  let x : A := ⟨u,hx⟩
  refine ⟨A,(CharP.charP_iff_prime_eq_zero hp).mpr ?_,x,rfl,?_⟩
  · rw [← map_natCast (residue A),residue_eq_zero_iff,
      A.valuation_lt_one_iff,← A.mem_nonunits_iff]
    simpa using hp'
  · rw [← map_natCast (residue A),← sub_eq_zero,← map_sub,residue_eq_zero_iff,
      A.valuation_lt_one_iff,← A.mem_nonunits_iff]
    have hx' := hv (X-(a : ℤ[X])) (by rw [map_sub,map_natCast,show ψ X = a from aeval_X _,sub_self])
    rw [map_sub,map_natCast,show φ X = u from aeval_X _] at hx'
    simpa [x] using hx'

namespace Red

variable {u v x : K} {s t r : ResidueField A}

theorem mem (h : Red A u s) : u ∈ A := by
  obtain ⟨a,rfl,_⟩ := h
  exact a.prop

theorem read (h : Red A u s) (hu : u ∈ A) : residue A ⟨u,hu⟩ = s := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ha

theorem ne (h : Red A u s) (hs : s ≠ 0) : u ≠ 0 := by
  obtain ⟨a,rfl,ha⟩ := h
  intro he
  have h₀ : a = 0 := Subtype.ext he
  exact hs (by rw [← ha,h₀,map_zero])

theorem int (A : ValuationSubring K) (n : ℤ) : Red A (n : K) n := ⟨n,by simp⟩
theorem nat (A : ValuationSubring K) (n : ℕ) : Red A (n : K) n := ⟨n,by simp⟩
theorem zero (A : ValuationSubring K) : Red A 0 0 := ⟨0,rfl,map_zero _⟩
theorem one (A : ValuationSubring K) : Red A 1 1 := ⟨1,rfl,map_one _⟩

theorem add (h : Red A u s) (g : Red A v t) : Red A (u+v) (s+t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a+b,rfl,map_add _ _ _⟩

theorem sub (h : Red A u s) (g : Red A v t) : Red A (u-v) (s-t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a-b,rfl,map_sub _ _ _⟩

theorem neg (h : Red A u s) : Red A (-u) (-s) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨-a,rfl,map_neg _ _⟩

theorem mul (h : Red A u s) (g : Red A v t) : Red A (u*v) (s*t) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a*b,rfl,map_mul _ _ _⟩

theorem pow (h : Red A u s) (n : ℕ) : Red A (u^n) (s^n) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨a^n,rfl,map_pow _ _ _⟩

theorem solve (h : Red A u s) (g : Red A v t) (ht : t ≠ 0)
    (hx : v*x = u) (hr : t*r = s) : Red A x r := by
  obtain ⟨a,rfl,rfl⟩ := h
  have hv := g.ne ht
  obtain ⟨b,rfl,rfl⟩ := g
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp ht)
  have he : b*(c*a) = a := by rw [← mul_assoc,hc,one_mul]
  refine ⟨c*a,mul_left_cancel₀ hv ?_,mul_left_cancel₀ ht ?_⟩
  · rw [hx]
    exact congrArg Subtype.val he
  · rw [hr,← map_mul,he]

end Red

end J2.Good
