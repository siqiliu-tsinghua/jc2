module

public import J2.FiveRows.Head

/-! # Descending determination of the companion including its constant coefficient -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {x : K}

def weight (k : ℕ) (f : ℕ → K) := (jacWeight 8 18 6 0 k 0 : K)*f 6

def rest (k : ℕ) (f g d : ℕ → K) :=
  (if 11 ≤ k+6 then 2*g (k+6-11) else 0) -
    ∑ i ∈ Finset.range 6, (jacWeight 8 18 i 0 (k+6-i) 0 : K)*f i*d (k+6-i)

def head (F : Series K) : ℕ → K := fun k => F k 0

theorem Rows.descend (h : Rows T) (k : ℕ) :
    weight k (head (T 6))*T 8 k 0 = rest k (head (T 6)) (head (T 7)) (head (T 8)) := by
  have he := h.fd (k+6) 0 (by decide)
  simp only [Fold.row,Fold.coeffs,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at he
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 6+1 ≤ k+6+1)),Finset.sum_range_succ,
    Nat.add_sub_cancel] at he
  · exact eq_sub_iff_add_eq'.mpr he
  intro i _ hi
  rw [Finset.mem_range] at hi
  have hf : T 6 i 0 = 0 := not_ne_iff.mp fun hn => by
    have hh := cell_spec.mp (h.sparse 6 i 0 (by decide) hn)
    omega
  rw [hf,mul_zero,zero_mul]

def testThird (p : ℕ) (f g d : ℕ → ℕ) :=
  (List.range 15).all fun k =>
    let a := fun i => (f i : ZMod p)
    let w := (jacWeight 8 18 6 0 k 0 : ZMod p)*a 6
    decide (w ≠ 0 ∧ w*d k = (if 11 ≤ k+6 then 2*(g (k+6-11) : ZMod p) else 0) -
      ((List.range 6).map fun i => (jacWeight 8 18 i 0 (k+6-i) 0 : ZMod p)*a i*d (k+6-i)).sum)

theorem third_ok {p : ℕ} [CharP K p] {f g d : ℕ → ℕ} (h : testThird p f g d = true)
    (hk : k ≤ 14) :
    weight k (fun i => (f i : K)) ≠ 0 ∧
    weight k (fun i => (f i : K))*d k = rest k (fun i => (f i : K)) (fun i => g i) (fun i => d i) := by
  let φ := ZMod.castHom (dvd_refl p) K
  have ht := of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))
  dsimp only at ht
  rw [list_range] at ht
  constructor
  · have hn := (map_ne_zero_iff φ (ZMod.castHom_injective K)).mpr ht.1
    simpa only [weight,map_mul,map_intCast,map_natCast] using hn
  simpa only [weight,rest,map_mul,map_intCast,map_natCast,map_sub,map_sum,map_ofNat,
    apply_ite φ,map_zero] using congrArg φ ht.2

theorem Initial.third [CharP (ResidueField O) 199] (g : Initial O T) (h : Rows T) :
    ∀ k, Red O (T 8 k 0) (start 8 k) := by
  intro k
  induction ht : 15-k using Nat.strong_induction_on generalizing k with
  | h i ih =>
    by_cases hk : k ≤ 14
    · have hw := (Red.int O (jacWeight 8 18 6 0 k 0)).mul (g.first 6)
      have hn := third_ok (K := ResidueField O) (p := 199) (f := start 6) (g := start 7)
        (d := start 8) (by decide +kernel) hk
      refine Red.solve ?_ hw hn.1 (h.descend k) hn.2
      unfold rest head
      refine Red.sub ?_ (red_range (n := 5) ?_)
      · split
        · exact (Red.ofNat O 2).mul (g.second _)
        exact Red.zero O
      intro j hj
      exact ((Red.int O _).mul (g.first j)).mul (ih _ (by omega) _ rfl)
    exact outside h (by rw [cell_spec]; omega) (by change 15 ≤ k; omega)

theorem Initial.all [CharP (ResidueField O) 199] (g : Initial O T) (h : Rows T) :
    ∀ r k, Red O (T r k 0) (start r k) := by
  intro r k
  by_cases hr : r ≤ 8
  · interval_cases r
    · exact outside h (by rw [cell_spec]; omega) (by change 0 ≤ k; omega)
    all_goals first | exact g.approx _ (by decide) (by decide) _ | exact g.root _ |
      exact g.first _ | exact g.second _ | exact g.third h _
  apply outside h (by rw [cell_spec]; omega)
  unfold roots
  split <;> first | omega | exact Nat.zero_le _

end J2.FiveRows
