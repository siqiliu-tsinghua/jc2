module

public import J2.TwoTen.Nine.Column
public import J2.Cluster.Forced
public import J2.Residue.Descend

/-! # The two square-root coefficients on the ninefold origin -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open MvPolynomial Residue

namespace Zero
variable {K : Type*} [Field K] {P Q : Plane K} {v u : K}

def weight (a : K) := (y K-C a*x K^2)^2

theorem test_weight (a : K) (T : Plane K) :
    ∃ W, test 7 2 0 0 (zoom 7 2 (C a+x K^(5-2)*T)) (weight a) =
      x K^14*W ∧ border W = Polynomial.X^2 := by
  refine ⟨(y K+x K^3*zoom 7 2 T)^2,?_,by simp⟩
  simp only [test,weight,zoom,map_sub,map_zero,map_add,map_mul,map_pow,subst_y,subst_x,subst_C]
  ring

theorem nine [CharZero K] [IsAlgClosed K] (h : Chart P Q 2 3 33 11 9)
    (hp : Grid P 1 3 (-24)) (hq : Grid Q 1 3 (-36))
    (ha : (border P).coeff 18 = u^2) (hb : (border Q).coeff 27 = u^3)
    (hv : Value P Q 18 240 35 v) :
    v ≠ 0 ∧ ((∀ a, Value P (weight a*Q) 18 240 42 0) → False) := by
  obtain ⟨U,V,path,h',t⟩ := h.forced_grid h.parent_index hp hq
    (by decide +kernel) (by decide : Nat.Coprime 7 2) rfl
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 3) rfl (by decide) rfl
  have hf : EndForm 2 3 9 2 (initialCol U 7 2 (2*9)) (initialCol V 7 2 (3*9)) u
      ((↑(2:ℕ):K)*J/3) := by
    refine ⟨h'.first.column_degree t.ap t.bp t.first,h'.second.column_degree t.ap t.bp t.second,
      (t.first.initial_top t.bp).trans ?_,(t.second.initial_top t.bp).trans ?_,
      fun _ => t.first.initial_gap t.coprime,fun _ => t.second.initial_gap t.coprime,?_⟩
    · rw [path.border_eq.1]; exact ha
    · rw [path.border_eq.2]; exact hb
    simpa using he
  have hJ : (↑(2:ℕ):K)*J/3 ≠ 0 := by norm_num [hn]
  obtain ⟨L,hd,hr,hdiv⟩ := (hv.shifts (by decide) path).leading (by decide)
    t.ap t.bp t.first t.second rfl (by decide) hf.da
  constructor
  · intro hz
    exact TwoTen.Nine.fifth hf hJ hd hdiv (by rw [hr,hz,zero_mul])
  intro hw
  obtain ⟨a,T,ht⟩ := path.grid_second h hp (d := 5) (by decide) (by intro a ha he; omega)
  have hc : Carry (center 0 P) (center 0 Q) U V 0 (C a+x K^(5-2)*T) := by
    simp only [center,map_zero,add_zero,subst_id]
    exact ht
  have h₁ : Value (center 0 P) (center 0 (weight a*Q)) 18 240 42 0 := by
    simpa [center] using hw a
  obtain ⟨W,hW,hb'⟩ := test_weight a T
  obtain ⟨M,hd',hr',hdiv'⟩ := hc.leading h₁ (by decide) t.ap t.bp t.first t.second
    hW rfl (by decide) hf.da
  rw [hb'] at hdiv'
  exact TwoTen.Nine.sixth hf hJ hd hdiv hd' hdiv' (hr'.trans (zero_mul _))

end Zero

end J2.TwoTwentyFive
