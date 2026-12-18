module

public import J2.Orbit363.Mixed
public import J2.Cover.Grid

/-! # Keeping the residue index and cyclic character of the weighted tests -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}


variable {u Λ μ ν ω θ σ ξ : K} {L₀ D₀ Z Y : K[X]}
variable {h h' : ℤ}

abbrev Four (P : Plane K) (h : ℤ) := Grid P 1 4 h

theorem Four.congr (e : Four P h) (hh : 4 ∣ h-h') : Four P h' := by
  intro d hd
  have := e d hd
  norm_num at this ⊢
  omega

theorem Four.add (e : Four P h) (g : Four Q h) : Four (P+Q) h :=
  fun w hw => (Finset.mem_union.mp (MvPolynomial.support_add hw)).elim (e w) (g w)

theorem four_y (K : Type*) [Field K] : Four (y K) (-1) := by
  intro w hw
  rw [y,MvPolynomial.support_X,Finset.mem_singleton] at hw
  simp [hw]

theorem four_cubic (b α β : K) : Four (cubic b α β) 1 := by
  have hx := grid_x K 1 4
  have hy := four_y K
  exact Four.add (Four.add (Four.add (Four.congr (hy.pow 3) (by decide))
    (Four.congr ((grid_C b 1 4).mul ((hx.pow 3).mul (hy.pow 2))) (by decide)))
    (Four.congr ((grid_C α 1 4).mul ((hx.pow 2).mul hy)) (by decide)))
    (Four.congr ((grid_C β 1 4).mul (hx.pow 5)) (by decide))

structure Fit (b α β : K) (G : Plane K) (n : ℕ) (h : ℤ) : Prop where
  grid : Four G h
  tests : ∀ ⦃P Q⦄, Tests P Q b α β → ∀ ⦃i j : ℕ⦄, n+j+11 < i →
    Quiet P Q (G*cubic b α β^j) i

namespace Fit

theorem use_test (e : Fit b α β G n h) (hs : Tests P Q b α β) (hi : n+11 < i) :
    Quiet P Q G i := by simpa using e.tests hs (j := 0) hi

theorem weaken (e : Fit b α β G n h) (hm : n ≤ m) (he : 4 ∣ h-h') :
    Fit b α β G m h' := ⟨e.grid.congr he,fun _ _ hy _ _ hi => e.tests hy (by omega)⟩

theorem add (e : Fit b α β G n h) (o : Fit b α β H n h) : Fit b α β (G+H) n h := by
  refine ⟨Four.add e.grid o.grid,?_⟩
  intro P Q hs i j hi
  rw [add_mul]
  exact (e.tests hs hi).add (o.tests hs hi)

theorem scale (e : Fit b α β G n h) (a : K) : Fit b α β (MvPolynomial.C a*G) n h := by
  refine ⟨by simpa only [zero_add] using (grid_C a 1 4).mul e.grid,?_⟩
  intro P Q hs i j hi
  rw [mul_assoc]
  exact (e.tests hs hi).scale a

theorem sub (e : Fit b α β G n h) (o : Fit b α β H n h) : Fit b α β (G-H) n h := by
  simpa [sub_eq_add_neg] using e.add (o.scale (-1))

theorem pad (e : Fit b α β G n h) (k : ℕ) : Fit b α β (x K^k*G) (n+k) (k+h) := by
  refine ⟨by simpa only [mul_one] using ((grid_x K 1 4).pow k).mul e.grid,?_⟩
  intro P Q hs i j hi
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ i by omega)
  simpa only [map_one,one_mul,mul_assoc] using
    (e.tests hs (i := l) (j := j) (by omega)).pad 1 k

theorem times (e : Fit b α β G n h) : Fit b α β (G*cubic b α β) (n+1) (h+1) := by
  refine ⟨e.grid.mul (four_cubic b α β),?_⟩
  intro P Q hs i j hi
  rw [mul_assoc,← pow_succ']
  exact e.tests hs (by omega)

theorem binom (e : Fit b α β G n h) (a : K) :
    Fit b α β (G*(cubic b α β-MvPolynomial.C a*x K)) (n+1) (h+1) := by
  have h₁ := e.times
  have h₂ : Fit b α β (G*(MvPolynomial.C a*x K)) (n+1) (h+1) := by
    rw [mul_comm G,mul_assoc]
    simpa [add_comm] using (e.pad 1).scale a
  rw [mul_sub]
  exact h₁.sub h₂

theorem monomial (b α β : K) (k : ℕ) (hk : k ≤ 2) :
    Fit b α β (y K^k) (k/2) (-k) := by
  refine ⟨by simpa using (four_y K).pow k,?_⟩
  intro P Q hs i j hi
  exact hs hk (by omega)

theorem unit (b α β : K) : Fit b α β 1 0 0 := by
  simpa using monomial b α β 0 (by decide)

theorem point (b α β : K) : Fit b α β (y K) 0 (-1) := by
  simpa using monomial b α β 1 (by decide)

end Fit

end J2.Orbit363
