module

public import J2.Mother26.Angle.Model
public import J2.Good.Balance

/-! # Reading the coefficient checks in characteristic 37 -/

@[expose] public section
namespace J2.Mother26.Angle
open Polynomial

variable {K : Type*} [Field K] {σ : ℕ → K} {m : Model}
  {F G S E : ℕ → K} {n d : ℕ} {f g l : Polynomial K}

def Represents (σ : ℕ → K) (u : ℕ → Word) (F : ℕ → K) : Prop :=
  ∀ i, Encodes σ i (u i) (F i)

theorem encodes_one (σ : ℕ → K) : Encodes σ 0 (1,1) 1 := by
  simpa [Powers.val,Powers.key,atom] using
    Encodes.single (σ := σ) ⟨0,0,0,0,0,0⟩ 1 (d := 0) rfl

theorem line_exists (σ : ℕ → K) (d : ℕ) (data : List Terms) :
    ∃ F : ℕ → K, Represents σ (line d data) F ∧ F 0 = 1 ∧ ∀ i, d < i → F i = 0 := by
  choose f hf using fun i => pack_sound σ i (data[i-1]?.getD [])
  refine ⟨fun i => if i = 0 then 1 else if i ≤ d then f i else 0,?_,by simp,?_⟩
  · intro i
    dsimp only [line]
    split
    · subst i
      exact encodes_one _
    split
    · exact hf _
    exact .nil
  intro i hi
  simp [show i ≠ 0 by omega,show ¬ i ≤ d by omega]

theorem error_exists (σ : ℕ → K) (m : Model) :
    ∃ E : ℕ → K, Represents σ m.E E ∧ ∀ i, i < 12 → E i = 0 := by
  choose e he using fun i => pack_sound σ i (m.residual[i-12]?.getD [])
  refine ⟨fun i => if i < 12 then 0 else e i,?_,fun _ hi => ite_eq_left hi⟩
  intro i
  dsimp only [Model.E]
  split
  · exact .nil
  exact he _

theorem aux_rep (hl : l.coeff 0 = 1) (hd : l.natDegree ≤ 6) :
    Represents l.coeff aux l.coeff := by
  intro i
  by_cases hi : i ≤ 6
  · interval_cases i
    · rw [hl]; exact encodes_one _
    · simpa [Powers.val,Powers.key,aux] using Encodes.single (σ := l.coeff) ⟨1,0,0,0,0,0⟩ 1 (d := 1) rfl
    · simpa [Powers.val,Powers.key,aux] using Encodes.single (σ := l.coeff) ⟨0,1,0,0,0,0⟩ 1 (d := 2) rfl
    · simpa [Powers.val,Powers.key,aux] using Encodes.single (σ := l.coeff) ⟨0,0,1,0,0,0⟩ 1 (d := 3) rfl
    · simpa [Powers.val,Powers.key,aux] using Encodes.single (σ := l.coeff) ⟨0,0,0,1,0,0⟩ 1 (d := 4) rfl
    · simpa [Powers.val,Powers.key,aux] using Encodes.single (σ := l.coeff) ⟨0,0,0,0,1,0⟩ 1 (d := 5) rfl
    · simpa [Powers.val,Powers.key,aux] using Encodes.single (σ := l.coeff) ⟨0,0,0,0,0,1⟩ 1 (d := 6) rfl
  rw [coeff_eq_zero_of_natDegree_lt (show l.natDegree < i by omega)]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 7 ≤ i by omega)
  rw [hj,add_comm]
  exact .nil

def convolve (a : ℕ → ℕ → K) (F G : ℕ → K) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), a i (n-i) * (F i * G (n-i))

theorem conv_sound {u v : ℕ → Word} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ → K}
    (h : ∀ i j, (a i j : K) = b i j) (hu : Represents σ u F) (hv : Represents σ v G)
    (n : ℕ) : Encodes σ n (conv a u v n (n+1)) (convolve b F G n) := by
  suffices ∀ j ≤ n+1, Encodes σ n (conv a u v n j)
      (∑ i ∈ Finset.range j, b i (n-i)*(F i*G (n-i))) from this _ le_rfl
  intro j hj
  induction j with
  | zero => simpa [conv] using Encodes.nil (σ := σ) (d := n)
  | succ j ih =>
    have he := ((hu j).mul (hv (n-j))).scale_nat (a j (n-j))
    rw [Nat.add_sub_of_le (show j ≤ n by omega),h] at he
    rw [conv,Finset.sum_range_succ,add_comm]
    exact he.add (ih (by omega))

variable [CharP K 37]

def euler (m : ℕ) (F G : ℕ → K) (n : ℕ) :=
  convolve (fun i j => 27-(m:K)*i+j) F G n

def square (F : ℕ → K) (n : ℕ) :=
  convolve (fun _ _ => 1) F F n

private theorem factor_cast (m : ℕ) (hm : m ≤ 37) (i j : ℕ) :
    (factor m i j : K) = 27-(m:K)*i+j := by
  rw [factor,← CharP.cast_eq_mod K 37,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub hm,CharP.cast_eq_zero K 37,Nat.cast_ofNat]
  ring

private theorem diag_ne (h : (27*27+135*n+31*n*n)%37 ≠ 0) :
    (27*27+135*(n:K)-6*n*n) ≠ 0 := by
  have hi : ((↑(27*27+135*n+31*n*n : ℕ)):K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K 37]
    exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  push_cast at hi
  intro he
  apply hi
  linear_combination he+(n:K)^2*thirty_seven K

theorem Model.read (hm : m.check = true) (hf : Represents σ m.F F)
    (hg : Represents σ m.G G) (hs : Represents σ m.S S) (he : Represents σ m.E E)
    (hl : Represents σ aux σ) (hn : 0 < n) (hb : n ≤ 22) :
    euler 3 F σ n = 27 * G n ∧
    euler 2 G σ n = 27 * square F n + 27 * E n ∧
    (n ≤ 11 → square S n = F n ∧ (27*27+135*(n:K)-6*n*n) ≠ 0) := by
  have h := List.all_eq_true.mp hm (n-1) (List.mem_range.mpr (by omega))

  rw [Nat.sub_add_cancel hn] at h
  simp only [checkRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  have h10 : (↑(10:ℕ):K) = -27 := by
    rw [Nat.cast_ofNat]
    linear_combination thirty_seven K
  refine ⟨?_,?_,fun ht => ?_⟩
  · have hx := conv_sound (factor_cast 3 (by decide)) hf hl n
    have hz := (hx.add ((hg n).scale_nat 10)).zero (by omega) h.1.1
    rw [h10] at hz
    unfold euler
    linear_combination hz
  · have hx := conv_sound (factor_cast 2 (by decide)) hg hl n
    have hy := conv_sound (a := fun _ _ => 10) (b := fun _ _ => -27)
      (fun _ _ => h10) hf hf n
    have hz := ((hx.add hy).add ((he n).scale_nat 10)).zero (by omega) h.1.2
    rw [h10] at hz
    have hc : convolve (fun _ _ => (-27:K)) F F n = -27*square F n := by
      simp [square,convolve,Finset.mul_sum]
    rw [hc] at hz
    unfold euler
    linear_combination hz
  · obtain ⟨hp,hd⟩ := h.2.resolve_left (by omega)
    refine ⟨?_,diag_ne hd⟩
    have hx := conv_sound (a := fun _ _ => 1) (b := fun _ _ => 1)
      (fun _ _ => Nat.cast_one) hs hs n
    have hz := (hx.add ((hf n).scale_nat 36)).zero (by omega) hp
    rw [neg_one K] at hz
    unfold square
    linear_combination hz

end J2.Mother26.Angle
