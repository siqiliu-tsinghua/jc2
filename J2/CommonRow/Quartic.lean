module

public import J2.CommonRow.Weierstrass

/-! # The cubic remainder on a light branch of multiplicity two -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K]
    {P Q S R F : K[X]} {l v : K}

omit [CharZero K] in
private theorem drop {n : ℕ} (h : F = P + R) (hr : R.natDegree ≤ n)
    (hf : F.natDegree ≤ n) : P.natDegree ≤ n := by
  rw [show P = F-R by rw [h]; ring]
  exact natDegree_sub_le .. |>.trans (max_le hf hr)

/-- If the principal part of the quotient by a quartic has a quadratic
remainder, a Weierstrass combination of degree at most five is affine
in that quartic. -/
theorem quartic (hp : P.natDegree = 4) (hs : S.natDegree = 2) (hr : R.natDegree ≤ 2)
    (he : F = (P*S+R)^2-P^3+C l*P+C v)
    (hd : F.natDegree = 3 ∨ F.natDegree = 5) : False := by
  have hp' : P ≠ 0 := ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega)
  have hs' : S ≠ 0 := ne_zero_of_natDegree_gt (show 0 < S.natDegree by omega)
  have h₀ : (P^2*(S^2-P)).natDegree ≤ 8 := by
    apply drop (F := F) (R := 2*P*S*R+C l*P+R^2+C v) (by rw [he];ring) _ (by omega)
    compute_degree; omega
  have h₁ : (S^2-P).natDegree = 0 := by
    by_cases hn : S^2-P = 0
    · simp [hn]
    rw [natDegree_mul (pow_ne_zero _ hp') hn,natDegree_pow,hp] at h₀
    omega
  obtain ⟨a,ha⟩ : ∃ a : K, S^2-P = C a := ⟨_,eq_C_of_natDegree_eq_zero h₁⟩
  have h₂ : (P*S*(2*R+C a*S)).natDegree ≤ 5 := by
    apply drop (F := F) (R := (C l-C a^2)*P+R^2+C v) _ _ (by omega)
    · rw [he,← ha];ring
    compute_degree; omega
  have h₃ : 2*R+C a*S = 0 := by
    by_contra hn
    rw [natDegree_mul (mul_ne_zero hp' hs') hn,natDegree_mul hp' hs'] at h₂
    omega
  have hu : 4*F = C (4*l-3*a^2)*P+C (a^3+4*v) := by
    rw [he,map_sub,map_mul,map_mul,map_add,map_mul,map_pow,map_pow,map_ofNat,map_ofNat,← ha]
    rw [← ha] at h₃
    linear_combination (4*P*S+2*R-(S^2-P)*S)*h₃
  have hne : F ≠ 0 := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  have hfo : (4*F).natDegree = F.natDegree := by
    rw [natDegree_mul (by norm_num) hne];simp
  rw [hu] at hfo
  by_cases h : 4*l-3*a^2 = 0
  · rw [h,map_zero,zero_mul,zero_add,natDegree_C] at hfo;omega
  have hm := natDegree_mul (C_ne_zero.mpr h) hp'
  rw [natDegree_C,hp] at hm
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,hm];decide),hm] at hfo
  omega

theorem Expansion.odd_quartic {U V : Plane K} {G : ℕ → Plane K → Plane K → Plane K}
    (g : Expansion 2 3 G) (hp : (border U).natDegree = 4) (hq : (border V).natDegree = 6)
    (hd : (border (G 0 U V)).natDegree = 3 ∨ (border (G 0 U V)).natDegree = 5)
    (hr : R.natDegree ≤ 2) (h : border U ∣ border V-R) : False := by
  obtain ⟨i,j,s,l,v,he⟩ := g.weierstrass 0 U V
  obtain ⟨S,hh⟩ := h
  have h₁ := natDegree_sub_eq_left_of_natDegree_lt (show R.natDegree < (border V).natDegree by omega)
  rw [hh] at h₁
  have hs : S.natDegree = 2 := by
    by_cases h : S = 0
    · rw [h,mul_zero,natDegree_zero] at h₁;omega
    rw [natDegree_mul (ne_zero_of_natDegree_gt (show 0 < (border U).natDegree by omega)) h] at h₁
    omega
  have hp' : (border U+C s).natDegree = 4 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,hp];decide),hp]
  have hs' : (S+C i).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,hs];decide),hs]
  apply quartic (l := l) (v := v) (R := R+C j-C s*(S+C i)) hp' hs' _ _ hd
  · compute_degree; omega
  rw [he]
  simp only [Nat.zero_mul,pow_zero,mul_one,map_add,map_mul,map_sub,map_pow,border_C]
  rw [show border V = R+border U*S by linear_combination hh]
  ring

omit [CharZero K] in
theorem First.full_degree {T U : Plane K} {i a b m : ℕ} (h : First T i F)
    (ha : 0 < a) (hb : 0 < b) (he : zoom a b T = x K^m * U)
    (hm : b*i+a*F.natTrailingDegree = m) :
    (border U).natDegree = F.natTrailingDegree := by
  have hh : J2.entry (zoom a b T) m F.natTrailingDegree ≠ 0 := by
    rw [← hm,entry_zoom a hb,h.entry]
    exact coeff_natTrailingDegree_ne_zero.mpr h.ne
  rw [he,entry_row] at hh
  have hn : border U ≠ 0 := fun hz => hh (by rw [hz,coeff_zero])
  have h' : First U 0 (border U) := ⟨hn,U,by simp,rfl⟩
  have := (h.compare hb he h').1
  exact le_antisymm (Nat.le_of_mul_le_mul_left (show a*(border U).natDegree ≤ a*F.natTrailingDegree by omega) ha)
    (le_natDegree_of_ne_zero hh)

end J2.CommonRow
