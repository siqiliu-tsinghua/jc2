module

public import J2.SevenTen.Resonance

/-! # Source corrections to the two rational powers -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}
variable {ξ η δ τ a₀ a₁ a₂ b₀ b₁ b₂ : K[X]} {l μ : K}

theorem left (p : K[X]) (h : Agree n f g) : Agree n (p*f) (p*g) := (Agree.refl p).mul h
theorem right (p : K[X]) (h : Agree n f g) : Agree n (f*p) (g*p) := h.mul (Agree.refl p)

theorem finish (h : Agree n f g) (he : g = k) : Agree n f k := he ▸ h

/-- Multiplication by the source delays a discrepancy by seventeen places. -/
theorem delay (l : K) (h : Agree m f g) (hn : n ≤ m+17) :
    Agree n (C l*X^17*f) (C l*X^17*g) := by
  rw [mul_comm (C l*X^17),mul_comm (C l*X^17)]
  exact gain h (dvd_mul_left ..) hn

theorem first_delay (hh : H = C a*low 16 (k^11)) (hl : 5*l = 77*J*a) :
    Agree 20 (77*(C J*X^17)*H) (5*(C l*X^17)*k^11) := by
  have h := delay J (left (C a) (low_agree 16 (k^11))) (by decide : 20 ≤ 16+17)
  rw [hh,mul_assoc]
  refine finish (left 77 h) ?_
  have hz := congrArg (C : K →+* K[X]) hl
  simp only [map_mul,map_ofNat] at hz
  linear_combination -X^17*k^11*hz

theorem second_delay (hf : Agree 36 f (k^5)) (hu : ξ = C a*Formal.first k)
    (he : G-correction a f k = C r*X^31+C c*(X^17*f^2)) (hl : 5*l = 77*J*a) :
    Agree 36 (70*(C J*X^17)*G)
      (50*(C l*X^17)*k^10*ξ+5*(C (14*J*c)*X^34)*k^10) := by
  have hh : Agree 19 G (C (11*a^2)*(k^10*Formal.first k)+C c*(X^17*k^10)) := by
    have h₀ := (hf.pow 2).lower (by decide : 19 ≤ 36)
    rw [← pow_mul,show 5*2 = 10 by decide] at h₀
    have ht := (low_agree 32 (f^2*Formal.first k)).lower (by decide : 19 ≤ 32)
    rw [sub_eq_iff_eq_add'.mp he,correction]
    have hz : Agree 19 (C r*X^31) 0 := by
      rw [Agree,sub_zero]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _
    have h₁ := hz.add (left (C c) (left (X^17) h₀))
    rw [zero_add] at h₁
    exact (left _ (ht.trans (right _ h₀))).add h₁
  rw [mul_assoc,hu]
  refine finish (left 70 (delay J hh (by decide : 36 ≤ 19+17))) ?_
  have hz := congrArg (C : K →+* K[X]) hl
  simp only [map_mul,map_pow,map_ofNat] at hz ⊢
  linear_combination -10*X^17*k^10*C a*Formal.first k*hz

/-- Data needed to pass from the two polynomial outputs to the two rational
powers. The extra monomials δ and τ are retained until the final cancellation. -/
structure Expansion (f g e b d w k ξ η δ τ : K[X]) : Prop where
  k0 : k.eval 0 = 1
  base : Agree 36 f (k^5)
  partner : Agree 17 g (k^7)
  first : Agree 36 e (5*k^4*ξ)
  second : Agree 36 (2*d) (5*k^4*η+20*k^3*ξ^2)
  ve : X^16 ∣ e
  vd : X^31 ∣ d
  vξ : X^16 ∣ ξ
  vη : X^31 ∣ η
  vδ : X^17 ∣ δ
  small : Agree 20 (det f g e b) (5*δ*k^11)
  large : Agree 36 (det f g (2*d) (2*w)) (2*e*b+(50*δ*k^10*ξ+5*τ*k^10))

variable [CharZero K]

theorem Angle.expand (h : Angle f g e b d w J)
    (hk : Jet 1 5 36 f k) :
    ∃ H G l μ a r, Expansion f g e b d w k (u H k) (v H G k) (C l*X^17) (C μ*X^34) ∧
      u H k = C a*Formal.first k ∧ Agree 36 (v H G k)
        (C (11*a^2)*Formal.second f k+C r*X^31*direction k) := by
  have hf := hk.congr.symm
  rw [pow_one] at hf
  have hg : Agree 17 g (k^7) := by
    have hg₀ : g.eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero,h.g0]
    have ht : Jet 7 5 17 f (k^7) := by
      refine ⟨by decide,hk.base,by rw [eval_pow,hk.value,one_pow],?_⟩
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      exact ((hf.symm.pow 7).lower (by decide))
    exact (ht.compare hg₀).mp ((jet_iff (by decide) hk.base hg₀).mpr
      (by rw [h.head]; exact dvd_mul_left _ _))
  obtain ⟨H,G,s⟩ := h.effects
  obtain ⟨hp,hq⟩ := s.orders h hf hk.value
  obtain ⟨a,ha,hu⟩ := first_gen hk.value s.hdeg hp
  obtain ⟨r,c,he⟩ := residual hf h.f0 h.df s.gdeg ha hq
  have hl : 5*(77*J*a/5) = 77*J*a := by ring
  refine ⟨H,G,77*J*a/5,14*J*c,a,r,⟨hk.value,hf,hg,s.read1 hf,s.read2 hf,h.ve,h.vd,hp,hq,
    dvd_mul_left ..,?_,?_⟩,hu,?_⟩
  · rw [s.det1 h.head]
    exact first_delay ha hl
  · rw [s.det2 h.head]
    exact (Agree.refl _).add (second_delay hf hu he hl)
  have hv := second_formula (G := G) hf ha
  rw [he] at hv
  exact hv.trans ((Agree.refl _).add (removed hf r c))

end J2.SevenTen.Grid
