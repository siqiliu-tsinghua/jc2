module

public import J2.RationalMinors.Change
public import J2.Residue.Compare

/-! # One common denominator for all entries of a rational moment matrix -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

/-- Numerators for all moments through index 2d, with common
denominator A times the leading coefficient in the second variable. -/
def Rows (P Q : Plane K) (m d : ℕ) (A : K[X]) (M : ℕ → K[X]) : Prop :=
  ∀ j ≤ 2*d, ∃ R, Fraction P (y K^j*Q) m A R ∧ slice R (m-1) = M j

theorem rows (hp : Bound (axis 1) P m) (hm : 0 < m) (hn : slice P m ≠ 0) (d : ℕ) :
    ∃ A M, A ≠ 0 ∧ Rows P Q m d A M := by
  have ht (j : ℕ) : ∃ n R, Fraction P (y K^j*Q) m (slice P m^n) R := by
    obtain ⟨_,hq⟩ := bound_exists (y K^j*Q) (axis 1)
    exact fraction hp hm hq
  choose n R hR using ht
  let l := (Finset.range (2*d+1)).sup n
  let T (j : ℕ) := along (slice P m^(l-n j))*R j
  refine ⟨slice P m^l,fun j => slice (T j) (m-1),pow_ne_zero _ hn,?_⟩
  intro j hj
  have hle : n j ≤ l := Finset.le_sup (f := n) (Finset.mem_range.mpr (by omega))
  obtain ⟨H,he⟩ := (hR j).data
  refine ⟨T j,⟨((along_bound _).mul (hR j).low).mono (by omega),
    along (slice P m^(l-n j))*H,?_⟩,rfl⟩
  conv_lhs => rw [← Nat.sub_add_cancel hle,pow_add,map_mul,mul_assoc,he]
  unfold T
  ring

namespace Rows
variable (t₀ : Rows P Q m d A M)
include t₀

theorem translate (z : K) :
    Rows (translateX z P) (translateX z Q) m d (A.comp (X+C z)) (fun i => (M i).comp (X+C z)) := by
  intro i hi
  obtain ⟨R,hr,he⟩ := t₀ i hi
  refine ⟨translateX z R,?_,by rw [slice_translateX,he]⟩
  have ht := hr.translate z
  rwa [map_mul,map_pow,show translateX z (y K) = y K from subst_y ..] at ht

theorem change (hm' : 0 < m) (hp : Bound (dir a b) P r) (hq : Bound (dir a b) Q s) :
    ∃ t A' L, Rows (reindex (dir a b) r 1 P) (reindex (dir a b) s 1 Q) m d A' L ∧
      Change a b t (A*slice P m) (A'*slice (reindex (dir a b) r 1 P) m) ∧
      ∀ j ≤ 2*d, Change a b (t+s-r+b+j*b) (M j) (L j) := by
  have hh (j : ℕ) (hj : j ≤ 2*d) :
      ∃ (R T : Plane K) (v : ℤ), Fraction P (y K^j*Q) m A R ∧ slice R (m-1) = M j ∧
        along A*(y K^j*Q) = P*T+R ∧ Bound (dir a b) T (v+(j*b+s)-r) ∧
        Bound (dir a b) R (v+(j*b+s)) := by
    obtain ⟨R,hr,he⟩ := t₀ j hj
    obtain ⟨T,ht⟩ := hr.data
    obtain ⟨v,hv⟩ := bound_exists T (dir a b)
    obtain ⟨w,hw⟩ := bound_exists R (dir a b)
    exact ⟨R,T,max (v+r) w-(j*b+s),hr,he,ht,hv.mono (by omega),hw.mono (by omega)⟩
  choose! R T v hv using hh
  obtain ⟨u,hu⟩ := bound_exists (along A) (dir a b)
  let D := max u ((Finset.range (2*d+1)).sup' (by simp) v)
  have hD := hu.mono (show u ≤ D from le_max_left ..)
  obtain ⟨A',hA'⟩ := (reindex_y (w := dir a b) D (along_bound A)).of_along
  have hv' (j : ℕ) (hj : j ≤ 2*d) : v j ≤ D :=
    le_trans (Finset.le_sup' v (Finset.mem_range.mpr (by omega))) (le_max_right ..)
  let L (j : ℕ) := reindex (dir a b) (D+(j*b+s)) 1 (R j)
  refine ⟨D+(r-m*b),A',fun j => slice (L j) (m-1),?_,
    (show Change a b D A A' from ⟨hD,hA'⟩).mul (row hp m),?_⟩
  · intro j hj
    obtain ⟨hr,_,he,ht,_⟩ := hv j hj
    have hle := hv' j hj
    have ht' : Bound (dir a b) (T j) (D+(j*b+s)-r) := ht.mono (by omega)
    have hy : Bound (dir a b) (y K^j) (j*b) := (bound_y K _).pow _
    refine ⟨L j,⟨reindex_y _ hr.low,reindex (dir a b) (D+(j*b+s)-r) 1 (T j),?_⟩,rfl⟩
    have hy' : reindex (dir a b) (j*b) 1 (y K^j) = y K^j := reindex_ypow _ _ _
    unfold L
    rw [← hA',← hy',← hy.reindex_mul hq,← hD.reindex_mul (hy.mul hq),he,map_add,
      ← hp.reindex_mul ht',show r+(D+(j*b+s)-r) = D+(j*b+s) by ring]
  intro j hj
  obtain ⟨_,he,_,_,hr⟩ := hv j hj
  have hle := hv' j hj
  rw [← he,show D+(r-m*b)+s-r+b+j*b = D+(j*b+s)-↑(m-1:ℕ)*b by
    rw [Nat.cast_sub hm',Nat.cast_one]; ring]
  exact row (hr.mono (show v j+(j*b+s) ≤ D+(j*b+s) by omega)) _

end Rows

end J2.RationalMinors
