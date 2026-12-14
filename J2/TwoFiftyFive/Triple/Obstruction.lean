module

public import J2.TwoFiftyFive.Triple.Linearize

/-! # A valuation-ring quotient detecting any surviving third-order error -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open IsLocalRing

universe u
variable {K : Type u} [Field K] {A : ValuationSubring K}
  {a b c d e f g h r t : A}

theorem smallest (s : List A) (hs : s ≠ []) : ∃ z ∈ s, ∀ x ∈ s, z ∣ x := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    by_cases h : s = []
    · exact ⟨x,by simp,by simp [h]⟩
    obtain ⟨z,hz,hd⟩ := ih h
    rcases ValuationRing.dvd_total x z with h₁|h₁
    · exact ⟨x,List.mem_cons_self,List.forall_mem_cons.mpr
        ⟨dvd_refl x,fun y hy => h₁.trans (hd y hy)⟩⟩
    exact ⟨z,List.mem_cons_of_mem _ hz,List.forall_mem_cons.mpr ⟨h₁,hd⟩⟩

/-- Retain the largest of the nine errors in absolute value, but kill
every product of it with a member of the maximal ideal. In particular
the comparison works for nondiscrete valuation rings. -/
theorem no_lift (ht : t ≠ 0) (ht' : residue A t = 0) (hp : t^4 ∣ (11:A))
    (hs : ∀ x ∈ errors a b c d e f g h r t, residue A x = 0)
    (hl : ∀ {R : Type u} [CommRing R] [Nontrivial R] [CharP R 11] (φ : A →+* R),
      (φ t)^4 = 0 → Lift (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ g) (φ h) (φ r) (φ t)) :
    False := by
  obtain ⟨z,hz,hd⟩ := smallest (errors a b c d e f g h r t) (by simp [errors])
  have h₃ := hd (t^3) List.mem_cons_self
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_dvd_iff] at h₃
    exact pow_ne_zero 3 ht h₃
  let I := Ideal.span {z} * maximalIdeal A
  let φ : A →+* A ⧸ I := Ideal.Quotient.mk I
  have hz' : φ z ≠ 0 := by
    intro he
    obtain ⟨v,hv,hve⟩ := Ideal.mem_span_singleton_mul.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp he)
    have hv' : v = 1 := mul_left_cancel₀ hn (hve.trans (mul_one _).symm)
    have hh := (residue_eq_zero_iff v).mpr hv
    rw [hv',map_one] at hh
    exact one_ne_zero hh
  let _ : Nontrivial (A ⧸ I) := ⟨φ z,0,hz'⟩
  have kill {x y : A} (hx : z ∣ x) (hy : residue A y = 0) : φ (x*y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr hx)
      ((residue_eq_zero_iff y).mp hy))
  have h₄ : (φ t)^4 = 0 := by
    rw [← map_pow,show t^4=t^3*t by ring]
    exact kill h₃ ht'
  have hc : φ 11 = 0 := by
    obtain ⟨q,hq⟩ := hp
    rw [hq,map_mul,map_pow,h₄,zero_mul]
  let _ : CharP (A ⧸ I) 11 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 11)).mpr (by simpa [map_ofNat] using hc)
  have herr : errors (φ a) (φ b) (φ c) (φ d) (φ e) (φ f) (φ g) (φ h) (φ r) (φ t) =
      (errors a b c d e f g h r t).map φ := by simp [errors,map_ofNat]
  have z₂ : (φ z)^2 = 0 := by rw [sq,← map_mul]; exact kill (dvd_refl z) (hs _ hz)
  have zt : φ z * φ t = 0 := by rw [← map_mul]; exact kill (dvd_refl z) ht'
  apply hz'
  refine (hl φ h₄).vanish h₄ z₂ zt ?_ _ ?_
  · rw [herr]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq⟩ := hd y hy
    exact ⟨φ q,by rw [hq,map_mul]⟩
  rw [herr]
  exact List.mem_map_of_mem hz

end J2.TwoFiftyFive.Triple
