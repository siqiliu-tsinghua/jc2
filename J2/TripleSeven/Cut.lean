module

public import J2.TripleSeven.Scale
public import J2.Approx.Nonzero

/-! # Removing the constant terms and powers of the smaller output -/

@[expose] public section
noncomputable section
namespace J2.TripleSeven
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {a t b c d J D E : K} {e r s k n : ℕ}

def cut (r k n : ℕ) (P Q : Plane K) := Q - C (entry Q k (n*r))*(x K^k*P^n)

theorem cut_low (P Q : Plane K) {i : ℕ} (hi : i < k) (r n j : ℕ) :
    entry (cut r k n P Q) i j = entry Q i j := by
  rw [cut,entry_sub,entry_scale,entry_x_pow_mul hi,mul_zero,sub_zero]

theorem Shape.cut_zero (g : Shape P r d) (hp : entry P 0 r = 1) (Q : Plane K) (k n : ℕ) :
    entry (cut r k n P Q) k (n*r) = 0 := by
  have hd : (border P).natDegree ≤ r := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [border_coeff,← entry]
    exact entry_zero g.degree (by omega)
  have ht : entry (P^n) 0 (n*r) = 1 := by
    rw [entry,← border_coeff,map_pow,Polynomial.coeff_pow_of_natDegree_le hd,border_coeff,
      ← entry,hp,one_pow]
  have he := entry_pad (P^n) 0 (n*r) k
  rw [zero_add] at he
  rw [cut,entry_sub,entry_scale,he,ht,mul_one,sub_self]

theorem Shape.cut_shape (g : Shape Q s d) (f : Shape P r d) (hk : 0 < k)
    (h : k+n*r = s) (hu : 5*(s/5) ≤ k+n*(5*(r/5))) :
    Shape (cut r k n P Q) s d := by
  refine ⟨g.degree.sub ?_,?_,?_,by rw [cut_low _ _ hk]; exact g.lead⟩
  · simpa only [← h,Nat.cast_add,Nat.cast_mul,ordinary,mul_one] using
      (((bound_x (K := K) ordinary).pow k).mul (f.degree.pow n)).C_mul (entry Q k (n*r))
  · have hx : Congruent (C (entry Q k (n*r))*(x K^k*P^n)) 2 s := by
      simpa only [h,mul_one,zero_add] using
        (congruent_C (entry Q k (n*r)) 2).mul
          (((congruent_X K 2 0).pow k).mul (f.parity.pow n))
    intro i hi
    exact (Finset.mem_union.mp (support_sub _ _ _ hi)).elim (g.parity i) (hx i)
  · rw [cut,map_sub,map_mul,subst_C,map_mul,map_pow,map_pow,subst_x]
    apply g.reg.sub
    apply ((((bound_x _ _).pow k).mul (f.reg.pow n)).C_mul _).mono
    simp only [inward,dir_zero,mul_neg,mul_one,← neg_add,neg_le_neg_iff]
    exact_mod_cast hu

theorem cut_source (h : k+n*r = s) (P Q : Plane K) :
    localJac r s P (cut r k n P Q) = localJac r s P Q := by
  have hu : (n:ℤ)*r ≤ s := by exact_mod_cast (by omega : n*r ≤ s)
  have he : ((s:ℤ)-n*r).toNat = k := by
    rw [← Nat.cast_mul]; omega
  have hz : localJac r r P P = 0 := by unfold localJac; ring
  have hn := localJac_pad hu r P (P^n)
  rw [he,localJac_pow,hz,mul_zero,mul_zero] at hn
  rw [cut,localJac_sub,localJac_C_mul,hn,mul_zero,sub_zero]

structure Fixed (r s : ℕ) (P Q : Plane K) : Prop where
  p : entry P r 0 = 0
  q : entry Q s 0 = 0
  first : entry Q (s-r) r = 0
  second : 2*r < s → entry Q (s-2*r) (2*r) = 0

theorem MonicPair.fix (g : MonicPair r s P Q c d t D E J) :
    ∃ U V, MonicPair r s U V c d t D E J ∧ Fixed r s U V ∧
      (∀ j, entry U 0 j = entry P 0 j) ∧ (∀ j, entry V 0 j = entry Q 0 j) := by
  have hh := g.ratio
  unfold Ratio at hh
  have hr : 0 < r := by omega
  have hs : 0 < s := by omega
  have hk : 0 < s-r := by omega
  have hh₁ : s-r+1*r = s := by omega
  obtain ⟨W,f,hf,hj,h₂⟩ : ∃ W, Shape W s d ∧ (∀ j, entry W 0 j = entry Q 0 j) ∧
      localJac r s P W = localJac r s P Q ∧ (2*r < s → entry W (s-2*r) (2*r) = 0) := by
    by_cases hx : 2*r < s
    · have hz : s-2*r+2*r = s := by omega
      exact ⟨_,g.right.cut_shape g.left (by omega) hz (by omega),
        cut_low P Q (by omega) r 2,cut_source hz P Q,fun _ => g.left.cut_zero g.p Q _ _⟩
    · exact ⟨Q,g.right,fun _ => rfl,rfl,fun h => (hx h).elim⟩
  let V := cut r (s-r) 1 P W
  have hu : r+0*s = r := by omega
  have hv : s+0*r = s := by omega
  have hw := f.cut_shape g.left hk hh₁ (by omega)
  have hp := g.left.cut_shape g.right hr hu (by omega)
  have hq := hw.cut_shape g.left hs hv (by omega)
  have he : localJac r s (cut s r 0 Q P) (cut r s 0 P V) = localJac r s P Q := by
    have hp' : cut s r 0 Q P = cut s r 0 (cut r s 0 P V) P := by simp [cut]
    rw [hp',localJac_swap,cut_source hu,← localJac_swap,cut_source hv]
    exact (cut_source hh₁ P W).trans hj
  have hf₁ : ∀ j, entry (cut s r 0 Q P) 0 j = entry P 0 j := cut_low Q P hr s 0
  have hf₂ : ∀ j, entry (cut r s 0 P V) 0 j = entry Q 0 j := fun j =>
    (cut_low P V hs r 0 j).trans ((cut_low P W hk r 1 j).trans (hf j))
  refine ⟨_,_,⟨⟨⟨hp,hq,he.trans g.source⟩,g.ratio,g.jn,g.en⟩,(hf₁ _).trans g.p,
    (hf₂ _).trans g.q⟩,⟨?_,?_,?_,?_⟩,hf₁,hf₂⟩
  · simpa only [zero_mul] using g.right.cut_zero g.q P r 0
  · simpa only [zero_mul] using g.left.cut_zero g.p V s 0
  · rw [cut_low _ _ (by omega)]
    simpa only [one_mul] using g.left.cut_zero g.p W (s-r) 1
  · intro he
    rw [cut_low _ _ (by omega),cut_low _ _ (by omega)]
    exact h₂ he

theorem Fixed.scale (g : Fixed r s P Q) (u : K) :
    Fixed r s (dilate u 1 1 P) (dilate u 1 1 Q) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [entry_dilate,g.p]
  · simp [entry_dilate,g.q]
  · simp [entry_dilate,g.first]
  · intro ht; simp [entry_dilate,g.second ht]

end J2.TripleSeven
