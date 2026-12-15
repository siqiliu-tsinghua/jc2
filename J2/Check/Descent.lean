module

public import J2.Check.Plug
public import J2.Check.Lanes.Consequence

/-! # Triangular elimination by verified substitutions and radical membership -/

@[expose] public section
noncomputable section
namespace J2.Check.Descent

/-- A linear row operation or a packed certificate for a power of the difference. -/
inductive Reason
  | rows (c : Combo)
  | power (a b k : ℕ) (data : List Lanes.Codes)

structure Step where
  x : ℕ
  rhs : Sum
  proof : Reason

def justify (p : ℕ) (fs : List Sum) (x : ℕ) (g : Sum) : Reason → Bool
  | .rows c => modProof p fs (x,1,g) c
  | .power a b k d =>
    Lanes.consequence p a b fs (add [(x,1)] (times (1,-1) g)) k d

def test (p : ℕ) (fs : List Sum) : List Step → Bool
  | [] => true
  | r::rs =>
    justify p fs r.x r.rhs r.proof &&
    clears [(r.x,1,r.rhs)] (rs.map Step.x) r.x &&
    test p (fs.map (plug p r.x r.rhs)) rs

def certificate (p : ℕ) (fs : List Sum) (xs : List ℕ) (rs : List Step) : Bool :=
  xs.all (rs.map Step.x).contains && test p fs rs

variable {K : Type*} [Field K] {σ : ℕ → K} {x p : ℕ} {g : Sum}
    {fs : List Sum} {xs : List ℕ} {rs : List Step} {r : Reason}

theorem justify_ok [CharP K p] (hp : 0 < p) (hq : p ≤ 64)
    (hz : Zeroes σ fs) (hc : justify p fs x g r = true) : Holds σ [(x,1,g)] := by
  apply (start _).cons
  cases r with
  | rows c => exact hz.modProof hc
  | power a b k d =>
    have ht := Lanes.consequence_ok hz hp hq (x := a) (y := b)
      (f := add [(x,1)] (times (1,-1) g)) (k := k) (cs := d) hc
    rw [eval_form,Nat.cast_one,one_mul]
    rw [eval_add,eval_times] at ht
    simp [eval,value_one] at ht
    exact sub_eq_zero.mpr (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm

theorem test_ok [CharP K p] (hp : 0 < p) (hq : p ≤ 64)
    (hz : Zeroes σ fs) (hc : test p fs rs = true) :
    ∀ x ∈ rs.map Step.x, value σ x = 0 := by
  induction rs generalizing fs with
  | nil => simp
  | cons r rs ih =>
    simp only [test,Bool.and_eq_true] at hc
    obtain ⟨⟨ha,hb⟩,ht⟩ := hc
    have hm := justify_ok hp hq hz ha
    have he := hm _ List.mem_cons_self
    rw [eval_form,Nat.cast_one,one_mul,sub_eq_zero] at he
    have hu := ih (next hz he.symm p) ht
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hs
    · exact hm.clears hu hb
    exact hu x hs

theorem sound [CharP K p] (hp : 0 < p) (hq : p ≤ 64) (hz : Zeroes σ fs)
    (hc : certificate p fs xs rs = true) : ∀ x ∈ xs, value σ x = 0 := by
  simp only [certificate,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at hc
  exact fun x hx => test_ok hp hq hz hc.2 x (hc.1 x hx)

end J2.Check.Descent
