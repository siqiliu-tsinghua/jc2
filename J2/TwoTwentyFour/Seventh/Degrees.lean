module

public import Mathlib.Tactic.ComputeDegree
public import J2.TwoTwentyFour.Seventh.Negative

/-! # Vanishing of the three odd coefficients and the reduced system -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Seventh
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {Q : Plane K} {J a c d l e m n w : K}
  {h b u v : Polynomial K}

omit [CharZero K] in
theorem drop_term {t p q : Polynomial K} {j : ℕ} (ha : a ≠ 0) (ht : t.natDegree = j)
    (hp : p.natDegree < j) (hq : q.natDegree < j) :
    (C a*(t+p)+q).natDegree = j := by
  have hf : (C a*(t+p)).natDegree = j := by
    rw [natDegree_C_mul ha,natDegree_add_eq_left_of_natDegree_lt (by omega),ht]
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hf]

theorem vanishing (g : Degrees h b u v) (he : (first h b u v a d l e n).natDegree = 0) :
    a = 0 ∧ d = 0 ∧ e = 0 := by
  have dh := g.dh
  have db := g.db
  have du := g.du
  have dv := g.dv
  unfold first at he
  have ha : a = 0 := by
    by_contra hn
    apply (by decide : (16:ℕ) ≠ 0)
    exact (drop_term hn (j := 16) (by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ (by
        intro hz; rw [hz,natDegree_zero] at dh; contradiction)),natDegree_ofNat,natDegree_pow,dh])
      (by compute_degree; omega) (by compute_degree; omega)).symm.trans he
  subst a
  rw [map_zero,zero_mul,zero_add] at he
  have hd : d = 0 := by
    by_contra hn
    apply (by decide : (12:ℕ) ≠ 0)
    exact (drop_term hn (j := 12) (by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ (by
        intro hz; rw [hz,natDegree_zero] at dh; contradiction)),natDegree_ofNat,natDegree_pow,dh])
      (by compute_degree; omega) (by compute_degree; omega)).symm.trans he
  subst d
  rw [map_zero,zero_mul,zero_add] at he
  refine ⟨rfl,rfl,?_⟩
  by_contra hn
  apply (by decide : (8:ℕ) ≠ 0)
  exact (drop_term hn (j := 8) (by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ (by
      intro hz; rw [hz,natDegree_zero] at dh; contradiction)),natDegree_ofNat,natDegree_pow,dh])
    (by compute_degree; omega) (by compute_degree; omega)).symm.trans he

structure System (h R u T : Polynomial K) (n α β κ δ : K) : Prop where
  hd : h.natDegree = 4
  rd : R.natDegree ≤ 1
  ud : u.natDegree ≤ 3
  td : T.natDegree ≤ 5
  origin : ∃ M : Polynomial K, M.natDegree = 2 ∧ (4*h+M^2).natDegree ≤ 1 ∧
    (T+8*M*u).natDegree ≤ 3
  kn : κ ≠ 0
  first : 2*R*u+C n*h = C α
  second : R*T+16*u^2 = C β
  third : last h R u T n = C κ*X^8+C δ

theorem system (g : Degrees h b u v) (f : Model Q h b u v J) (hj : J ≠ 0) :
    ∃ R T n α β κ δ, System h R u T n α β κ δ := by
  obtain ⟨a,c,d,l,e,m,n,w,hs⟩ := positive f
  obtain ⟨rfl,rfl,rfl⟩ := vanishing g (fixed f hs)
  obtain ⟨α,β,δ,κ,hκ,ha,hb,hc⟩ := three f hj hs
  obtain ⟨M,hM,h₁,h₂⟩ := g.origin
  refine ⟨4*b+C l,8*v+C m,n,α,β,κ,δ,g.dh,?_,g.du,?_,⟨M,hM,h₁,?_⟩,hκ,ha,hb,hc⟩
  · have := g.db
    compute_degree
    omega
  · have := g.dv
    compute_degree
    omega
  · rw [show 8*v+C m+8*M*u = 8*(v+M*u)+C m by ring]
    exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add]; exact h₂))
      (by rw [natDegree_C]; decide))

end J2.TwoTwentyFour.Seventh
