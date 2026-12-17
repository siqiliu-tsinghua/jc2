module

public import J2.SixteenFive.Sum
public import J2.Fifteen37.Four
public import J2.Poles.NestedSplit
public import J2.Cluster.Unique

/-! # The unique split at slope five elevenths and its two characters -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R H U V : Plane K}
    {u v a b z w t J δ : K} {f g A B T L : K[X]} {m n i j l k : ℕ}
open scoped Classical
variable [CharZero K] [IsAlgClosed K]

theorem model (h : Face 2 3 8 28 16 P Q f J) (ho : Orbits f L 11 5)
    (hl : Opposite.masses L = [1]) (hp : Cover.Character 6 11 5 P)
    (hq : Cover.Character 6 11 2 Q) : Model P Q f J (L.eval 0) := by
  have hm : L.Monic := by
    have hh := h.monic
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand ho.pp] at hh
    exact hh
  have hd : L.natDegree = 1 := by have := ho.total; rw [h.degree] at this; omega
  refine ⟨h,ho.nz,?_,ho.order_zero,?_,hp,hq⟩
  · have he : L = X+C (L.eval 0) := by
      have hc : L.coeff 1 = 1 := by rw [← hd,coeff_natDegree,hm.leadingCoeff]
      simpa only [hc,map_one,one_mul,coeff_zero_eq_eval_zero] using
        eq_X_add_C_of_natDegree_le_one hd.le
    conv_lhs => rw [ho.split,he]
    rw [map_add,expand_X,expand_C]
  obtain ⟨z,hz,h₁,h₂⟩ := ho.one_class hl
  intro w hw he
  rw [ho.order hw,h₂ w hw he,← ho.order hz,h₁]

/-- A scale chosen once for the split and used for all seven weights. -/
structure SplitData (P Q U V : Plane K) (a : K) : Prop where
  unit : a ≠ 0
  lower : ∀ {j i : ℕ} {v : K}, j ≤ 6 → Value P (y K^j*Q) 32 100 i v →
    11*i < 85+5*j → v = 0
  value : ∀ {j i l : ℕ} {v : K}, j ≤ 6 → Value P (y K^j*Q) 32 100 i v →
    l+(85+5*j) = 11*i → AtIndex U (y K^j*V) 32 100 l (a*v)

omit [CharZero K] [IsAlgClosed K] in
theorem split_data (t : Tie P Q 2 3 16 5 11) (ha : a ≠ 0) (hb : b ≠ 0) :
    SplitData P Q (MvPolynomial.C a*focus 5 11 32 P)
      (MvPolynomial.C b*focus 5 11 48 Q) (b/a) := by
  refine ⟨div_ne_zero hb ha,?_,?_⟩
  · intro j i v hj hv hi
    exact hv.early (by decide) t.ap t.bp t.first
      ((MomentOrder.y_lead K 5 11 j).1.initial_mul t.second).1 (by omega) (by omega)
  intro j i l v hj hv he
  rw [mul_left_comm]
  apply AtIndex.scale _ ha b
  rw [← pow_one Q] at hv
  simpa only [pow_one] using hv.weighted_child (by decide) t.ap t.bp t.first t.second
    (j := l) (M := 100) (by omega) (by omega)

theorem input (h : Fifteen37.Focus 16 P Q R f J) :
    ∃ U V : Plane K, ∃ g J u a, Model U V g J u ∧ SplitData P Q U V a := by
  have hc := h.at_zero h.order (by decide)
  have hp : Parent P 2 8 2 := by
    have he := GD.degree_sum f
    rw [h.degree] at he
    have h₀ : (0:K) ∈ f.roots.toFinset :=
      (GD.root_mem h.monic.ne_zero).mpr (by rw [h.order]; decide)
    rw [← Finset.add_sum_erase _ _ h₀,h.order] at he
    obtain ⟨z,hz⟩ : (f.roots.toFinset.erase 0).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at he
      contradiction
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hz
    have hd : f.rootMultiplicity z ∣ 2 := by
      have := (GD.root_mem h.monic.ne_zero).mp hm
      have := h.light z hn
      interval_cases f.rootMultiplicity z <;> decide
    have hi : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
    simpa only [hi,AlgHom.id_apply] using
      (parent_of_order (D := 8) (by decide) h.monic.ne_zero h.first hd 0)
  obtain ⟨H,L,t,c,s,_,ho,hl⟩ := unique_split hc hp (by decide +kernel)
    (show live 2 3 8 3 2 0 1 16 = [⟨5,11,8,28,5,[1]⟩] by decide +kernel) (by decide)
  obtain ⟨a,b,J,ha,hb,g⟩ := normalized_child hc t c s
  refine ⟨_,_,_,_,_,_,model g ho hl ?_ ?_,split_data t ha hb⟩
  · have he : Grid (focus 5 11 32 P) 5 11 (-((5:ℤ)*32)) := by
      simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
        Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one P).zero_child t.first
    exact (he.character (by decide) (by decide) (by decide)).scale a
  have he : Grid (focus 5 11 48 Q) 5 11 (-((5:ℤ)*48)) := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one Q).zero_child t.second
  exact (he.character (by decide) (by decide) (by decide)).scale b

end J2.SixteenFive
