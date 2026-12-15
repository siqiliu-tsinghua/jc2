module

public import J2.Sixteen.Test
public import J2.TwoTen.Nine.Sixth
public import J2.Cluster.Forced
public import J2.Residue.Descend

/-! # A common linear translation and the fifth and sixth square-root coefficients -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem second_weight (v : K) (T : Plane K) :
    ∃ W, test 9 2 0 v (zoom 9 2 (x K^(8-2)*T)) (weight v) =
      x K^18*W ∧ border W = X^2 := by
  refine ⟨(y K+x K^7*zoom 9 2 T)^2,?_,by simp⟩
  simp only [test,weight,zoom,map_sub,map_zero,map_mul,map_pow,subst_y,subst_x,subst_C,
    Nat.reduceSub]
  ring

omit [IsAlgClosed K] in
theorem second {A B W : K[X]} {u J : K} (h : EndForm 2 3 9 2 A B u J)
    (hn : J ≠ 0) (hw : W.degree < 18) (hd : A ∣ X^2*B-W) : W.coeff 17 ≠ 0 := by
  have ha : A ≠ 0 := by
    have hh := h.da
    intro hz
    rw [hz,natDegree_zero] at hh
    contradiction
  have ht := degree_mod_lt B ha
  rw [degree_eq_natDegree ha,h.da] at ht
  exact TwoTen.Nine.sixth h hn (T := B%A) (by simpa using ht)
    ⟨B/A,by linear_combination -(EuclideanDomain.mod_add_div B A)⟩ hw hd

theorem nine (h : Chart P Q 2 3 44 22 9) (hp : Grid P 6 7 (-192))
    (hq : Grid Q 6 7 (-288)) (ha : (border P).coeff 18 = v^2) (hb : (border Q).coeff 27 = v^3)
    (hv : Value P Q 18 256 45 0 ∨ (∀ a, Value P (weight a*Q) 18 256 54 0)) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced_grid (n := 44) (fun _ _ hv _ => hv) hp hq
    (by decide +kernel) (by decide : Nat.Coprime 9 2) rfl
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 7) rfl (by decide) rfl
  have hf : EndForm 2 3 9 2 (initialCol U 9 2 (2*9)) (initialCol V 9 2 (3*9)) v
      ((↑(2:ℕ):K)*J/7) := by
    refine ⟨h'.first.column_degree t.ap t.bp t.first,h'.second.column_degree t.ap t.bp t.second,
      (t.first.initial_top t.bp).trans ?_,(t.second.initial_top t.bp).trans ?_,
      fun _ => t.first.initial_gap t.coprime,fun _ => t.second.initial_gap t.coprime,?_⟩
    · rw [path.border_eq.1]; exact ha
    · rw [path.border_eq.2]; exact hb
    simpa using he
  have hJ : (↑(2:ℕ):K)*J/7 ≠ 0 := by norm_num [hn]
  rcases hv with hv|hv
  · obtain ⟨L,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
      t.ap t.bp t.first t.second rfl (by decide) hf.da
    exact TwoTen.Nine.fifth hf hJ hd hdiv (hr.trans (zero_mul _))
  obtain ⟨a,T,ht⟩ := path.grid_carry h hp (d := 8) (by decide) (by intro a ha he; omega)
  have hc : Carry (center 0 P) (center 0 Q) U V a (x K^(8-2)*T) := by
    simp only [center,map_zero,add_zero,subst_id]
    intro G m N i v hm hv
    simpa only [pow_one] using ht 1 1 (G := G) hm (by simpa only [pow_one] using hv)
  have hw : Value (center 0 P) (center 0 (weight a*Q)) 18 256 54 0 := by
    simpa [center] using hv a
  obtain ⟨W,hW,hb'⟩ := second_weight a T
  obtain ⟨M,hd,hr,hdiv⟩ := hc.leading hw (by decide) t.ap t.bp t.first t.second
    hW rfl (by decide) hf.da
  rw [hb'] at hdiv
  exact second hf hJ hd hdiv (hr.trans (zero_mul _))

end J2.Sixteen
