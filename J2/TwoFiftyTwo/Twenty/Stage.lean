module

public import J2.TwoFiftyTwo.Twenty.Split
public import J2.Cluster.Normalized

/-! # Normalized column and the simple roots outside the sevenfold pair -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] {P Q R H : Plane K} {z b J : K}
  {f L : Polynomial K}

abbrev left (P : Plane K) := focus 1 2 (2*20) P
abbrev right (Q : Plane K) := focus 1 2 (3*20) Q

structure Stage (P Q : Plane K) (z b : K) (f : Polynomial K) : Prop where
  nz : b ≠ 0
  tie : Tie P Q 2 3 20 1 2
  monic : f.Monic
  degree : f.natDegree = 20
  orbit : ∃ L, Orbits f L 2 0 ∧ masses L = [7,1,1,1]
  pole : f.rootMultiplicity b = 7
  other : f.rootMultiplicity (-b) = 7
  source : Source (left P) (right Q) 8 12 3
  clock : ∃ S c, Clock 3 4 f S c
  first : border (left P) = (C (z^4)*f)^2
  second : border (right Q) = (C (z^4)*f)^3
  child : ∀ a : K, a = b ∨ a = -b →
    Chart (center a (left P)) (center a (right Q)) 2 3 4 3 7

theorem front_pair (hm : f.Monic) (hd : f.natDegree = 20) {r : ℕ} (hp : Bound (inward 1 2) P (-↑(r*20:ℕ)))
    (hs : border P = (X^20*(X+C z)^4)^r)
    (hu : ∃ c : K, c ≠ 0 ∧ border (focus 1 2 (r*20) P) =
      C c*f^r) :
    border (focus 1 2 (r*20) P) = (C (z^4)*f)^r := by
  obtain ⟨c,_,he⟩ := hu
  have hm' := hm.pow r
  have hd' : (f^r).natDegree = r*20 := by rw [natDegree_pow,hd]
  have hp' : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) P (-((↑(1:ℕ):ℤ)*↑(r*20:ℕ))) := by simpa
  have ht := hp'.initial_top (by decide)
  change (border (focus 1 2 (r*20) P)).coeff (r*20) = _ at ht
  have hx := coeff_X_pow_mul (((X+C z)^4)^r) (r*20) 0
  rw [zero_add] at hx
  rw [he,coeff_C_mul,← hd',hm'.coeff_natDegree,hd',mul_one,hs,mul_pow,← pow_mul,
    mul_comm 20,hx,coeff_zero_eq_eval_zero,eval_pow,eval_pow,eval_add,eval_X,eval_C,zero_add] at ht
  rw [he,ht]
  simp only [mul_pow,map_pow]

variable [CharZero K] [IsAlgClosed K]

theorem stage_face (g : Face 2 3 12 2 24 P Q (X^20*(X+C z)^4) J) (hz : z ≠ 0) :
    ∃ b f, Stage P Q z b f := by
  have h₀ : (X^20*(X+C z)^4).rootMultiplicity 0 = 20 := by
    rw [rootMultiplicity_mul g.monic.ne_zero,order_pow X_ne_zero,row_order_zero,
      natTrailingDegree_X,mul_one,rootMultiplicity_eq_zero (by simp [IsRoot,hz]),add_zero]
  have h : Chart P Q 2 3 12 2 20 := g.at_zero h₀ (by decide)
  obtain ⟨H,L,t,u,s,ho,hl⟩ := resolve h
  have hn := s.col_ne t.bp
  obtain ⟨hm,hd,hp,hq⟩ := s.normalized t
  obtain ⟨b,hb,h₁⟩ := Cluster.realize hn ho (show 7 ∈ masses L by simp [hl])
  have h₂ : (col H).rootMultiplicity (-b) = 7 := by
    rw [← unit_order hn,ho.order (neg_ne_zero.mpr hb),neg_sq,← ho.order hb,unit_order hn,h₁]
  obtain ⟨S,hc,_⟩ := h.clock t u s
  refine ⟨b,unitLeading (col H),hb,t,hm,hd,⟨L,ho,hl⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (unit_order hn b).trans h₁
  · exact (unit_order hn (-b)).trans h₂
  · have hh := Chart.focus_source h t u
    norm_num only [Nat.cast_ofNat, Nat.reduceMul] at hh
    exact hh
  · exact ⟨S,-(↑(2:ℕ):K)/↑(2:ℕ),unit_clock hc⟩
  · exact front_pair (r := 2) (P := P) (z := z) hm hd (by simpa using t.first) g.first hp
  · exact front_pair (r := 3) (P := Q) (z := z) hm hd (by simpa using t.second) g.second hq
  intro a ha
  exact h.child (l := 7) t u s a (by rcases ha with rfl|rfl <;> assumption) (by decide)

omit [IsAlgClosed K] in
theorem Stage.light (h : Stage P Q z b f) (a : K) (ha : a ≠ b) (ha' : a ≠ -b)
    (hn : 0 < f.rootMultiplicity a) : f.rootMultiplicity a = 1 := by
  obtain ⟨L,ho,hl⟩ := h.orbit
  have hna : a ≠ 0 := by
    intro he
    subst a
    have hh := (rootMultiplicity_pos h.monic.ne_zero).mp hn
    rw [IsRoot,ho.split,pow_zero,one_mul,expand_eval,zero_pow (by decide)] at hh
    exact ho.nz hh
  have hc := Cover.two_orders ho.ne (show a^2 ≠ b^2 from
    mt sq_eq_sq_iff_eq_or_eq_neg.mp (not_or.mpr ⟨ha,ha'⟩))
  have hd := ho.total
  rw [h.degree] at hd
  rw [← ho.order hna,← ho.order h.nz,h.pole] at hc
  rw [ho.order hna] at hn ⊢ hc
  have hm := (masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hn,rfl⟩
  simp [hl] at hm
  omega

end J2.TwoFiftyTwo.Twenty
