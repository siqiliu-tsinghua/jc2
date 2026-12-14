module

public import J2.Fold.Head
public import J2.Good.Plane

/-! # Dilation and reduction of folded coefficient equations -/

@[expose] public section
noncomputable section
namespace J2.Fold
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {k m n r s : ℕ}
  {F G : Series K} {B D : Series (ResidueField A)} {w : Kernel ℤ}

/-- The two dilations weight the column and the layer independently. -/
def scale (a b d : K) (F : Series K) : Series K := fun i j => F i j*a*b^i*d^j

theorem scaled (F G : Series K) (w : Kernel K) (k m : ℕ) (a b c d : K) :
    row (scale a b d F) (scale c b d G) w k m = row F G w k m * (a*c*b^k*d^m) := by
  simp only [row,scale,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  have h₁ : b^x*b^(k-x) = b^k := by rw [← pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hx |> Nat.le_of_lt_succ)]
  have h₂ : d^y*d^(m-y) = d^m := by rw [← pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hy |> Nat.le_of_lt_succ)]
  rw [← h₁,← h₂]
  ring

theorem red_range {f : ℕ → K} {g : ℕ → ResidueField A}
    (h : ∀ i ≤ n, Red A (f i) (g i)) :
    Red A (∑ i ∈ Finset.range (n+1), f i) (∑ i ∈ Finset.range (n+1), g i) := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ _ (n+1)]
    exact (ih fun i hi => h i (by omega)).add (h _ le_rfl)

theorem row_reduce
    (hf : ∀ i j, j ≤ m → Red A (F i j) (B i j))
    (hg : ∀ i j, j ≤ m → Red A (G i j) (D i j))
    (h : row F G (coeffs w) k m = 0) : row B D (coeffs w) k m = 0 := by
  have he : Red A (row F G (coeffs w) k m) (row B D (coeffs w) k m) := by
    refine red_range fun i _ => red_range fun j hj => ?_
    exact (((Red.int A _).mul (hf i j hj)).mul (hg _ _ (Nat.sub_le m j)))
  rw [h] at he
  exact he.unique (Red.zero _)

theorem log_head (hf : F 0 0 = 1) (hg : G 0 0 = 1)
    (h : ∀ j ≤ k, row F G (coeffs (logWeight s r)) j 0 = 0) :
    Head (k := k) s r G F := by
  refine ⟨hg,hf,?_⟩
  intro j hj
  rw [← neg_zero,← h j hj]
  simp only [row,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero,coeffs,jacWeight,logWeight]
  rw [← Finset.sum_range_reflect,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  push_cast
  ring

def testHead (p r s : ℕ) (f g : ℕ → ℕ) (n : ℕ) :=
  (List.range n).all fun a => decide (
    ((List.range (a+1)).map fun i =>
      ((s:ZMod p)*(i+1)-r*↑(a-i:ℕ))*f (i+1)*g (a-i)).sum =
      r*((a:ZMod p)+1)*g (a+1))

theorem list_range {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

theorem Head.reduce {p : ℕ} [CharP (ResidueField A) p] {f g : ℕ → ℕ}
    (h : Head (k := k) r s F G) (hpos : 0 < r) (hsize : r*n < p)
    (hn : n ≤ k) (hf : ∀ i ≤ n, Red A (F i 0) (f i)) (hg : g 0 = 1)
    (ht : testHead p r s f g n = true) :
    ∀ i ≤ n, Red A (G i 0) (g i) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [h.right,hg,Nat.cast_one]; exact Red.one A
    | succ a =>
      have hr : Red A
          (∑ i ∈ Finset.range (a+1), ((s:K)*(i+1)-r*↑(a-i:ℕ))*F (i+1) 0*G (a-i) 0)
          (∑ i ∈ Finset.range (a+1), ((s:ResidueField A)*(i+1)-r*↑(a-i:ℕ))*f (i+1)*g (a-i)) := by
        refine red_range fun i hi' => ?_
        exact ((((Red.nat A s).mul ((Red.nat A i).add (Red.one A))).sub
          ((Red.nat A r).mul (Red.nat A (a-i)))).mul (hf (i+1) (by omega))).mul
            (ih (a-i) (by omega) (by omega))
      refine hr.solve ((Red.nat A r).mul ((Red.nat A a).add (Red.one A))) ?_
        (h.next (hi.trans hn)).symm ?_
      · rw [← Nat.cast_succ,← Nat.cast_mul,Ne,CharP.cast_eq_zero_iff _ p]
        exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpos (Nat.succ_pos _))
          (lt_of_le_of_lt (Nat.mul_le_mul_left _ hi) hsize)
      · have he := of_decide_eq_true (List.all_eq_true.mp ht a (List.mem_range.mpr hi))
        rw [list_range] at he
        simpa only [map_add,map_mul,map_sub,map_natCast,map_one,map_sum] using
          (congrArg (ZMod.castHom (dvd_refl p) (ResidueField A)) he.symm)

end J2.Fold
