module

public import J2.TripleSixteen.Recurrence
public import J2.Check.Remainder

/-! # Checking the triangular equations and the remaining lower coefficients -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Check

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}
variable {σ : ℕ → K} {a e r v : Series} {xs ys us vs : List Check.Sum} {w : ℤ}
  {i k o : ℕ}

def euler (a : Series) : Series := fun i => scaleSum i (a i)

theorem euler_spec (ha : ModelsCoeffs σ a A) :
    ModelsCoeffs σ (euler a) (GD.radial A) := by
  intro i
  rw [euler,eval_scaleSum,ha,GD.radial_coeff,Int.cast_natCast]

def bracket (a e : Series) := (((euler a).prod e).scalar 5).diff (a.prod (euler e))

theorem bracket_spec (ha : ModelsCoeffs σ a A) (he : ModelsCoeffs σ e H) :
    ModelsCoeffs σ (bracket a e) (GD.theta 5 1 A H) := by
  simpa only [GD.theta,Nat.cast_ofNat,Nat.cast_one,one_mul,Int.cast_ofNat,map_ofNat,bracket]
    using (((euler_spec ha).prod he).scalar 5).diff (ha.prod (euler_spec he))

def left (a e r : Series) :=
  ((bracket a e).prod r).diff (((a.prod e).prod (euler r)).scalar 4)

theorem left_spec (ha : ModelsCoeffs σ a A) (he : ModelsCoeffs σ e H)
    (hr : ModelsCoeffs σ r L) : ModelsCoeffs σ (left a e r) (first A H L) := by
  simpa only [left,first,Int.cast_ofNat,map_ofNat] using ((bracket_spec ha he).prod hr).diff
    (((ha.prod he).prod (euler_spec hr)).scalar 4)

def right (a r v : Series) :=
  (bracket a v).diff ((Series.var.prod (r.pow 3)).scalar 11)

theorem right_spec (ha : ModelsCoeffs σ a A) (hr : ModelsCoeffs σ r L)
    (hv : ModelsCoeffs σ v D) : ModelsCoeffs σ (right a r v) (second A L D) := by
  simpa only [right,second,Int.cast_ofNat,map_ofNat] using (bracket_spec ha hv).diff
    (((ModelsCoeffs.var σ).prod (hr.pow 3)).scalar 11)

def scan (o k : ℕ) (w : ℤ) (s : Series) (xs : List Check.Sum) :=
  (List.range k).all fun i => modZero 37 (minus (s (o+i)) (scaleSum w (Series.table xs i)))

variable [CharP K 37]

theorem scan_spec (ha : ModelsCoeffs σ a A) (hs : scan o k w a xs = true)
    (hi : i < k) : A.coeff (o+i) = w*Check.eval σ (Series.table xs i) := by
  have hz := eval_modZero (σ := σ) (List.all_eq_true.mp hs i (List.mem_range.mpr hi))
  rw [eval_minus,ha,eval_scaleSum,sub_eq_zero] at hz
  exact hz

theorem scan_high (ha : ModelsCoeffs σ a A) (hs : scan o k w a xs = true)
    (hi : i < k) (hj : xs.length ≤ i) : A.coeff (o+i) = 0 := by
  rw [scan_spec ha hs hi,Series.table,List.getElem?_eq_none hj]
  exact mul_zero _

theorem scan_zero (ha : ModelsCoeffs σ a A) (hs : scan o k w a xs = true)
    (hw : (w:K) ≠ 0) (hl : xs.length ≤ k)
    (hz : ∀ i < xs.length, A.coeff (o+i) = 0) : Zeroes σ xs := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  have he := scan_spec ha hs (hi.trans_le hl)
  rw [hz i hi,Series.table,List.getElem?_eq_getElem hi] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hw

def firstCheck (n h l : ℕ) (a e : Series) (us xs : List Check.Sum) :=
  us.length ≤ l+1 && Series.table us l == [(1,1)] && xs.length+2 ≤ n+h &&
  scan 2 10 1 (left a e (.table us)) xs

theorem System.read_L (s : System n h l d A H L D) (sz : Sizes n h l d)
    (ha : ModelsCoeffs σ a A) (he : ModelsCoeffs σ e H)
    (hs : firstCheck n h l a e us xs = true) :
    ModelsCoeffs σ (.table us) L ∧ Zeroes σ xs := by
  simp only [firstCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨hu,ht⟩,hl⟩,hs⟩ := hs
  have hr := ModelsCoeffs.table σ us
  have hg := left_spec ha he hr
  have hw := sz.weight
  have hq := sz.above
  have hL : L = realize σ us := by
    apply s.determine_L sz (Nat.le_of_lt_succ (realize_lt _ (by omega) hu))
    · rw [← hr,ht]
      simp [Check.eval,value_one]
    intro i hi
    rw [show n+h+i = 2+(n+h+i-2) by omega]
    exact scan_high hg hs (by omega) (by omega)
  rw [← hL] at hr hg
  exact ⟨hr,scan_zero hg hs (by simp) (by omega) fun i _ => s.first_zero _ (by omega)⟩

def secondCheck (n l d : ℕ) (a r : Series) (vs ys : List Check.Sum) :=
  vs.length ≤ d+1 && ys.length+1 ≤ n && scan 1 (3*l+1) 11 (right a r (.table vs)) ys

theorem System.read_D (s : System n h l d A H L D) (sz : Sizes n h l d)
    (ha : ModelsCoeffs σ a A) (hr : ModelsCoeffs σ r L)
    (hs : secondCheck n l d a r vs ys = true) :
    ModelsCoeffs σ (.table vs) D ∧ Zeroes σ ys := by
  simp only [secondCheck,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨hv,hl⟩,hs⟩ := hs
  have hV := ModelsCoeffs.table σ vs
  have hg := right_spec ha hr hV
  have hw := sz.extra
  have hD : D = realize σ vs := by
    apply s.determine_D sz (Nat.le_of_lt_succ (realize_lt _ (by omega) hv))
    intro i hi
    rw [show n+i = 1+(n+i-1) by omega]
    exact scan_high hg hs (by omega) (by omega)
  rw [← hD] at hV hg
  have hn : ((11:ℤ):K) ≠ 0 := by
    rw [Int.cast_ofNat,← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 37]
    decide
  exact ⟨hV,scan_zero hg hs hn (by omega) fun i _ => by rw [s.second_zero,coeff_zero]⟩

end J2.TripleSixteen
