module

public import J2.TwoForty.SevenPole
public import J2.Residue.FifthSeries
public import J2.Residue.UnitLeading

/-! # The two conjugate sevenfold centers on the 35/15 crossing -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H G B W : Plane K} {z a c d J : K} {f : Polynomial K}

open MvPolynomial in
theorem reverse_two (c d : K) :
    Bound (mixed 5 2) (cubicWeight 0 c d) (-1) ∧
    border (reindex (mixed 5 2) (-1) 1 (cubicWeight 0 c d)) = Polynomial.X := by
  rw [cubicWeight,map_zero,sub_zero,mul_sub]
  constructor
  · refine (((((bound_x _ _).pow 3).mul (bound_y _ _)).mono (by decide)).sub
      ((((bound_x _ _).pow 3).mul (bound_C _ _)).mono (by decide))).sub
        (((bound_x _ _).C_mul _).mono (by decide))
  rw [show x K^3*y K = monomial (idx 3 1) 1 by simp [monomial_pair],
    show x K^3*MvPolynomial.C c = monomial (idx 3 0) c by simp [monomial_pair,mul_comm],
    show MvPolynomial.C d*x K = monomial (idx 1 0) d by simp [monomial_pair]]
  simp only [map_sub,reindex_term]
  norm_num [wt_idx]

variable [CharZero K] [IsAlgClosed K]

theorem two_seven (h : Face 3 4 5 3 15 P Q f J) (hg : border G = X)
    (hp : Piece Q (G*P^2) B W 60 100) (hb : border B = border Q)
    (hv : entry W 10 59 = 0) (hQ : Cover.Character 5 2 20 Q)
    (hG : Cover.Character 5 2 29 (G*P^2))
    (ha : a ≠ 0) (ho : ∀ t : K, t^2 = a^2 → f.rootMultiplicity t = 7)
    (hl : ∀ t : K, t ≠ 0 → t^2 ≠ a^2 → 2*(f.rootMultiplicity t+7) ≤ 15)
    (h₀ : 0 < f.rootMultiplicity 0) (h₁ : f.rootMultiplicity 0 ≤ 1) : False := by
  have ht := ho a rfl
  have hs : PowerSource Q (G*P^2) 20 30 3 :=
    ⟨P,15,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  have hx : Vanishes (center a Q) (center a (G*P^2)) 28 100 10 := by
    rw [h.second] at hb
    refine Cover.orbit_zero hp hb h.monic h.degree ((rootMultiplicity_pos h.monic.ne_zero).mp h₀)
      (by decide) hQ hG (by decide) (a := 1) (by decide) (by decide) (by decide)
      (by decide) ha ht ho ?_ hv
    intro w hw hn
    have hh : f.rootMultiplicity w ≤ 1 := by
      by_cases he : w = 0
      · rwa [he]
      have := hl w he hn
      omega
    rintro v ⟨_,_,hr,hb,he⟩
    by_contra h'
    have := hr.power_weight (by omega) hb (by decide : 10+2*20 < 100)
      (he.trans_ne h') (hs.centered w) (by omega)
    omega
  have g := h.chart ht (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero a
  rw [ht] at hF
  have form := t.endForm g Shifts.refl h.first h.second (h.centered a) hF (d := 1) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hdiv⟩ := hx.unit_leading (by rwa [hg,eval_X]) (by decide)
    t.ap t.bp t.second t.first rfl (by decide) form.db
  exact seven_pole form (by norm_num [h.jn]) hd hr hdiv

theorem ninth (h : Routed P Q H z 3 4 45 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩) : False := by
  obtain ⟨T,δ,hh,hs,hw⟩ := fifth_input (b := 15) h (by decide)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨U,V,B,W,J,d,hf,hp,hb,hv,hQ,hG⟩ := fifth_series h.toBranch hh hs hw 0
    (by decide : 0 < 2) (fun d => (reverse_two δ d).1) (F := 29) rfl (e := 14) rfl
    (by decide : 10 < 100) (by decide)
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h.toBranch
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h.toBranch
  exact two_seven hf (reverse_two δ d).2 hp hb hv hQ hG ha ho hl h₀ (by omega)

end J2.TwoForty
