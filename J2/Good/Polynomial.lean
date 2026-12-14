module

public import J2.Good.Horner
public import J2.Good.ProjectivePair

/-! # Simultaneous reduction of polynomial differential identities -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {p q : Polynomial K}
    {P Q : Polynomial (ResidueField A)} {u v : K} {s t : ResidueField A} {n : ℕ}

def RedPoly (A : ValuationSubring K) (p : Polynomial K) (P : Polynomial (ResidueField A)) :=
  ∃ U : Polynomial A, U.map A.subtype = p ∧ U.map (residue A) = P

theorem Red.eq (h : Red A u s) (g : Red A v t) (he : u = v) : s = t :=
  h.unique (he.symm ▸ g)

theorem Red.const (h : Red A u s) : RedPoly A (C u) (C s) := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨C a,map_C _,map_C _⟩

namespace RedPoly

theorem eq (h : RedPoly A p P) (g : RedPoly A q Q) (he : p = q) : P = Q := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨V,rfl,rfl⟩ := g
  rw [Polynomial.map_injective A.subtype A.subtype_injective he]

theorem coeff (h : RedPoly A p P) (i : ℕ) : Red A (p.coeff i) (P.coeff i) := by
  obtain ⟨U,rfl,rfl⟩ := h
  rw [coeff_map,coeff_map]
  exact ⟨_,rfl,rfl⟩

theorem degree (h : RedPoly A p P) (hp : p.natDegree ≤ n) : P.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  exact fun i hi => (h.coeff i).of_eq_zero (coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi))

theorem eval (h : RedPoly A p P) (g : Red A u s) : Red A (p.eval u) (P.eval s) := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨a,rfl,rfl⟩ := g
  exact ⟨U.eval a,(eval_map_apply A.subtype a).symm,(eval_map_apply (residue A) a).symm⟩

theorem var (A : ValuationSubring K) : RedPoly A X X := ⟨X,map_X _,map_X _⟩

theorem nat (A : ValuationSubring K) (n : ℕ) : RedPoly A (n:Polynomial K) n :=
  ⟨n,Polynomial.map_natCast _ _,Polynomial.map_natCast _ _⟩

theorem ofNat (A : ValuationSubring K) (n : ℕ) [n.AtLeastTwo] :
    RedPoly A (ofNat(n):Polynomial K) ofNat(n) :=
  ⟨ofNat(n),Polynomial.map_ofNat _ _,Polynomial.map_ofNat _ _⟩

theorem one (A : ValuationSubring K) : RedPoly A 1 1 := ⟨1,Polynomial.map_one _,Polynomial.map_one _⟩

theorem add (h : RedPoly A p P) (g : RedPoly A q Q) : RedPoly A (p+q) (P+Q) := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨V,rfl,rfl⟩ := g
  exact ⟨U+V,Polynomial.map_add ..,Polynomial.map_add ..⟩

theorem sub (h : RedPoly A p P) (g : RedPoly A q Q) : RedPoly A (p-q) (P-Q) := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨V,rfl,rfl⟩ := g
  exact ⟨U-V,Polynomial.map_sub ..,Polynomial.map_sub ..⟩

theorem mul (h : RedPoly A p P) (g : RedPoly A q Q) : RedPoly A (p*q) (P*Q) := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨V,rfl,rfl⟩ := g
  exact ⟨U*V,Polynomial.map_mul ..,Polynomial.map_mul ..⟩

theorem pow (h : RedPoly A p P) (n : ℕ) : RedPoly A (p^n) (P^n) := by
  obtain ⟨U,rfl,rfl⟩ := h
  exact ⟨U^n,Polynomial.map_pow ..,Polynomial.map_pow ..⟩

theorem deriv (h : RedPoly A p P) : RedPoly A (derivative p) (derivative P) := by
  obtain ⟨U,rfl,rfl⟩ := h
  exact ⟨derivative U,(derivative_map ..).symm,(derivative_map ..).symm⟩

theorem dvd (h : RedPoly A p P) (g : RedPoly A q Q) (hm : p.Monic) (hd : p ∣ q) :
    P ∣ Q := by
  obtain ⟨U,rfl,rfl⟩ := h
  obtain ⟨V,rfl,rfl⟩ := g
  have hu := (Function.Injective.monic_map_iff A.subtype_injective).mpr hm
  apply Polynomial.map_dvd
  apply (modByMonic_eq_zero_iff_dvd hu).mp
  apply Polynomial.map_injective A.subtype A.subtype_injective
  rw [map_modByMonic _ hu,Polynomial.map_zero]
  exact (modByMonic_eq_zero_iff_dvd hm).mpr hd

end RedPoly

theorem Red.ofNat (A : ValuationSubring K) (n : ℕ) [n.AtLeastTwo] :
    Red A (ofNat(n):K) ofNat(n) := ⟨ofNat(n),map_ofNat A.subtype n,map_ofNat (residue A) n⟩

theorem Red.divide (h : Red A u s) (g : Red A v t) (ht : t ≠ 0) (x : K) (he : v*x = u) :
    Red A x (s/t) :=
  h.solve g ht he (by rw [mul_div_cancel₀ _ ht])

/-- Joint projectivization with weights one and two for the two
polynomial coordinates. The scalar has weight one. -/
theorem weighted_pair [IsAlgClosed K] (A : ValuationSubring K)
    (hu : u ≠ 0) (p q : Polynomial K) :
    ∃ (d : K) (e : ResidueField A) (P Q : Polynomial (ResidueField A)),
      d ≠ 0 ∧ Red A (d*u) e ∧ RedPoly A (C d*p) P ∧ RedPoly A (C (d^2)*q) Q ∧
        (e ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0) := by
  let I := Option (Fin (p.natDegree+1) ⊕ Fin (q.natDegree+1))
  let x : I → K := fun i => match i with
    | none => u
    | some (.inl j) => p.coeff j.val
    | some (.inr j) => q.coeff j.val
  let w : I → ℕ := fun i => match i with
    | some (.inr _) => 2
    | _ => 1
  have hw (i : I) : 0 < w i := by rcases i with _|⟨j|j⟩ <;> exact Nat.succ_pos _
  obtain ⟨d,hd,hm,i,hi⟩ := weighted A x w hw ⟨none,hu⟩
  have h₀ : u*d ∈ A := by simpa [x,w] using hm none
  let e : A := ⟨u*d,h₀⟩
  obtain ⟨U,hU⟩ := lift_multiple (A := A) (p := p) (d := d)
    (fun j hj => by simpa [x,w] using hm (some (.inl ⟨j,Nat.lt_succ_of_le hj⟩)))
  obtain ⟨V,hV⟩ := lift_multiple (A := A) (p := q) (d := d^2)
    (fun j hj => hm (some (.inr ⟨j,Nat.lt_succ_of_le hj⟩)))
  refine ⟨d,residue A e,U.map (residue A),V.map (residue A),hd,⟨e,mul_comm ..,rfl⟩,
    ⟨U,hU,rfl⟩,⟨V,hV,rfl⟩,?_⟩
  rcases i with _|j
  · left
    have h₁ : e = 1 := Subtype.ext (by change u*d = 1; simpa [x,w] using hi)
    rw [h₁,map_one]
    exact one_ne_zero
  cases j with
  | inl j => exact Or.inr (Or.inl (survives (residue A) hU (i := j.val)
      (by simpa [x,w] using hi)))
  | inr j => exact Or.inr (Or.inr (survives (residue A) hV (i := j.val) hi))

end J2.Good
