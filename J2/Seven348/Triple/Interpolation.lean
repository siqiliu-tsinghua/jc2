module

public import J2.Seven348.Triple.Model

/-! # Interpolation on a split cubic with three distinct roots -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}

theorem Three.vanish (p : Three T) (hd : U.natDegree ≤ 2)
    (he : ∀ z, T.eval z = 0 → U.eval z = 0) : U = 0 := by
  by_contra hn
  obtain ⟨r,s,t,h₁,h₂,h₃,hr,hs,ht⟩ := p.roots
  have hs' : ({r,s,t} : Finset K) ⊆ U.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,mem_roots hn]
    apply he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have hc := (Finset.card_le_card hs').trans
    ((Multiset.toFinset_card_le _).trans (card_roots' U))
  simp [h₁,h₂,h₃] at hc
  omega

theorem Three.dvd (p : Three T) (hm : T.Monic) (hd : T.natDegree = 3)
    (he : ∀ z, T.eval z = 0 → U.eval z = 0) : T ∣ U := by
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  apply p.vanish
  · have hn : T ≠ 1 := by intro e; rw [e,natDegree_one] at hd; contradiction
    have := natDegree_modByMonic_lt U hm hn
    omega
  intro z hz
  have h := congrArg (Polynomial.eval z) (modByMonic_add_div U T)
  simpa only [eval_add,eval_mul,hz,zero_mul,add_zero,he z hz] using h

theorem Three.constant (p : Three T) (hm : T.Monic) (hd : T.natDegree = 3)
    (hu : U.natDegree ≤ 3) (he : ∀ z, T.eval z = 0 → U.eval z = 0) :
    ∃ k : K, U = C k*T := by
  obtain ⟨V,rfl⟩ := p.dvd hm hd he
  by_cases hv : V = 0
  · exact ⟨0,by simp [hv]⟩
  rw [natDegree_mul hm.ne_zero hv] at hu
  exact ⟨V.coeff 0,by rw [mul_comm,← eq_C_of_natDegree_eq_zero (show V.natDegree = 0 by omega)]⟩

theorem Record.difference (s : Record T M D B c z) (ha : M.coeff 2-T.coeff 2 = 1) :
    (derivative T).eval z*(M.eval z)^5 = 1 := by rw [s.balance,ha,one_pow]

theorem Datum.fifth_form (f : Datum T M U B c) :
    ∃ b, B = C c*M+C b*T := by
  obtain ⟨b,hb⟩ := f.points.constant f.monic f.degree (U := B-C c*M)
    ((natDegree_sub_le ..).trans
      (max_le f.fifth ((natDegree_C_mul_le ..).trans f.size.le))) (fun z hz => by
      rw [eval_sub,eval_mul,eval_C,(f.localAt z hz).fifth,sub_self])
  exact ⟨b,sub_eq_iff_eq_add'.mp hb⟩

theorem square_difference (x t u v : K) :
    (cubic x t u+square v).coeff 2-(cubic x t u).coeff 2 = 1 := by
  simp [square,coeff_X_pow]

theorem Datum.clock_form {x t u v : K}
    (f : Datum (cubic x t u) (cubic x t u+square v) U B c) :
    cubic x t u ∣ derivative (cubic x t u)*square v^5-1 := by
  apply f.points.dvd f.monic f.degree
  intro z hz
  have he := (f.localAt z hz).difference (square_difference ..)
  rw [eval_add,hz,zero_add] at he
  rw [eval_sub,eval_mul,eval_pow,eval_one,he,sub_self]

end J2.Seven348.Triple
