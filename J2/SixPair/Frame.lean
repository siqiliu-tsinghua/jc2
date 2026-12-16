module

public import J2.SixPair.Signs
public import J2.Poles.TwoContributors
public import J2.Poles.Angle

/-! # One or two sixfold roots force a nonzero seventh coefficient -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

structure Sites (f : K[X]) : Prop where
  zero : f.rootMultiplicity 0 = 6
  one : f.rootMultiplicity 1 ≤ 1 ∨ f.rootMultiplicity 1 = 6
  other : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1

structure Frame (γ : ℕ) (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 2 3 7 6 14 γ P Q R f J, Sites f

theorem Sites.all (g : Sites f) (t : K) : f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 6 := by
  by_cases h₀ : t = 0
  · subst t; exact .inr g.zero
  by_cases h₁ : t = 1
  · subst t; exact g.one
  exact .inl (g.other _ h₀ h₁)

theorem no_children :
    Sieve.children 2 3 7 6 6 (Sieve.survives 2 3 6) = false := by decide +kernel

variable [CharZero K] [IsAlgClosed K]

theorem Frame.tie (h : Frame γ P Q R f J) (hz : f.rootMultiplicity z = 6) :
    Tie (center z P) (center z Q) 2 3 6 1 1 := by
  have ch := h.chart hz (by decide)
  obtain ⟨U,V,path,_,t⟩ := ch.forced no_children (by decide : Nat.Coprime 1 1) rfl
  cases path with
  | refl => exact t
  | push _ u _ s h =>
    have := s.after u h t
    have := u.ap
    omega

theorem Frame.angle {O : ValuationSubring K} [CharP (IsLocalRing.ResidueField O) 29]
    (h : Frame γ P Q R f J) (hz : f.rootMultiplicity z = 6)
    (he : f = (X-C z)^6*M) (hn : M.eval z ≠ 0)
    (hv : Value (center z P) (center z Q) 12 64 7 v) :
    Visible O J (M.eval z) v := by
  obtain ⟨A,B,T,form,hT,hT',hdiv⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 1) (b := 1) (d := 1)
    no_children (by decide) rfl rfl (by decide) rfl (by decide) he hv
  norm_num at form
  exact visible form hT hT' hdiv hn h.jn

theorem Frame.no_cancel (h : Frame γ P Q R f J) (hz : f.rootMultiplicity 1 = 6)
    (hv : Value (center 0 P) (center 0 Q) 12 64 7 v)
    (hu : Value (center 1 P) (center 1 Q) 12 64 7 (-v)) : False := by
  obtain ⟨M,g⟩ := pair_factor h.toData.toFace h.zero hz (d := 2) rfl
  obtain ⟨O,_⟩ := Good.over_prime K (by decide : Nat.Prime 29)
  have ha : f = (X-C 0)^6*((X-1)^6*M) := by rw [g.factor,span,map_zero,sub_zero,mul_pow,mul_assoc]
  have hb : f = (X-C 1)^6*(X^6*M) := by rw [ha,map_zero,sub_zero,map_one,mul_left_comm]
  have h₁ := h.angle (O := O) h.zero ha (by simpa using g.left) hv
  have h₂ := h.angle (O := O) hz hb (by simpa using g.right) hu
  norm_num at h₁ h₂
  obtain ⟨t,ht,he⟩ := h₁.opposite h₂ g.left (add_neg_cancel v)
  obtain ⟨T,hd,hT⟩ := g.reduce h.toData.toFace (by decide) h.other
  norm_num at hT
  have hn := normalize_clock g.monic g.degree g.left (T := T) (by linear_combination hT)
  obtain ⟨h₃,h₄⟩ := relations hn (by
    rw [← map_ofNat C (n := 29),natDegree_C_mul (by norm_num),natDegree_C_mul g.left]
    omega)
  exact signs ht h₃ h₄ he

theorem Frame.seventh (h : Frame γ P Q R f J) : entry R 7 27 ≠ 0 := by
  obtain ⟨O,_⟩ := Good.over_prime K (by decide : Nat.Prime 29)
  have hh : X^7 ∣ slice R 27 ∧ (slice R 27).coeff 7 ≠ 0 := by
    refine h.toData.toFace.two_contributors (h.table.forward 64) h.zero (by decide) (by decide)
      h.toSites.all (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro x hx i hi u hv
      have s := h.tie hx
      exact hv.early (by decide) s.ap s.bp s.first s.second (by omega) (by decide)
    · intro v hv
      obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
      rw [h.zero] at hg
      exact (h.angle (O := O) h.zero hg hn hv).ne
    intro x hx ht u hu hv
    have he : x = 1 := by by_contra hn; have := h.other _ hx hn; omega
    subst x
    exact h.no_cancel ht hu hv
  rw [← slice_coeff]
  exact hh.2

end J2.SixPair
