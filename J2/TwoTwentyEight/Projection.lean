module

public import J2.TwoTwentyEight.SecondSolve

/-! # A nonzero four-coordinate solution for one of the four degree bounds -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight.Candidate
open Polynomial Check

inductive Mode
  | full
  | line
  | short
  | pair
  deriving DecidableEq, Repr

def quadrics : Mode → Book
  | .full => fullQBook
  | .line => lineQBook
  | .short => []
  | .pair => pairQBook

variable {K : Type*} [Field K] {moving : Bool} (c : Candidate K moving)

def L := leftGap (model K) (Angular.mark c.i).z (Angular.mark c.j).z c.r c.d c.u c.w
def R := rightGap (model K) (Angular.mark c.i).z (Angular.mark c.j).z c.r c.d c.v c.t

variable (c : Candidate K)

def pairLine := 16*c.D.coeff 3+(18-14*(model K).coeff 1)*c.D.coeff 4

def slopeLine := c.D.coeff 5+(2-(model K).coeff 1)*c.D.coeff 6

def linear : Mode → Prop
  | .full => c.L+c.R = 0
  | .line => c.L = 0 ∧ c.R = 0
  | .short => c.L = 0 ∧ c.R = 0 ∧ c.D.coeff 5 = 0
  | .pair => c.D.coeff 5 = 0 ∧ c.pairLine = 0

def sources := [label 0,label 1,label 2,label 3,label 16,label 22,label 23]

variable [CharP K 5189]

omit [CharP K 5189] in
theorem outside (hd : c.d = 0) (hu : c.U.coeff 10 = 0) (hh : c.D.coeff 5 = 0)
    (he : c.D.coeff 6 = 0) :
    ∀ i ∈ sources, value c.assign i = 0 := by
  have x := c.data.left
  have y := c.data.right
  simp only [sources,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,c.val (i := 0) (by decide),c.val (i := 1) (by decide),
    c.val (i := 2) (by decide),c.val (i := 3) (by decide),c.val (i := 16) (by decide),
    c.val (i := 22) (by decide),c.val (i := 23) (by decide)]
  norm_num [coordinate,x.first,x.second,y.first,y.second,hd,hu,hh,he]

theorem projective (hb : Holds c.assign commonBook ∨ Holds c.assign pairedBook) :
    ¬ (c.d = 0 ∧ c.U.coeff 10 = 0 ∧ c.D.coeff 5 = 0 ∧ c.D.coeff 6 = 0) := by
  rintro ⟨hd,hu,hh,he⟩
  have hz := c.outside hd hu hh he
  rcases c.survives with h|h|h
  · exact h hd
  · exact h (c.uSeries.vanish c.first_solved hz (by decide +kernel))
  apply h
  rcases hb with hv|hv
  · exact c.vSeries.vanish hv hz (by decide +kernel)
  exact c.vSeries.vanish hv hz (by decide +kernel)

theorem project :
    (∃ m, c.linear m ∧ (m = .full ∨ m = .line ∧ c.slopeLine = 0 ∨ c.D.coeff 6 = 0) ∧
      Zeroes c.assign (residual (quadrics m))) ∧
      ¬ (c.d = 0 ∧ c.U.coeff 10 = 0 ∧ c.D.coeff 5 = 0 ∧ c.D.coeff 6 = 0) := by
  have base (h : (16*c.E-7*c.D^2).natDegree ≤ 7) : Holds c.assign commonBook :=
    (c.second_ok 1 7 7 (by simpa using h)).modBatch common_cert
  cases c.data.cases with
  | full hl hv =>
    have ho := c.second_ok 1 7 4 (by simpa using hv)
    exact ⟨⟨.full,hl,Or.inl rfl,(ho.modBatch fullQ_cert).residual⟩,
      c.projective (.inl (base (hv.trans (by decide))))⟩
  | line hl hr hd hv =>
    have ho := c.second_ok 1 7 6 (by simpa using hv)
    refine ⟨⟨.line,⟨hl,hr⟩,?_,(ho.modBatch lineQ_cert).residual⟩,
      c.projective (.inl (base (hv.trans (by decide))))⟩
    exact .inr (hd.elim Or.inr (fun h => .inl ⟨rfl,h⟩))
  | short hl hr hd hv =>
    exact ⟨⟨.short,⟨hl,hr,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd)⟩,
      .inr (.inr (coeff_eq_zero_of_natDegree_lt (by omega))),by simp [quadrics,Check.residual,Zeroes]⟩,c.projective (.inl (base hv))⟩
  | pair hd hl hv =>
    have h : ((2:Polynomial K)*(16*c.E)-15*c.D^2).natDegree ≤ 6 := by
      norm_num [← mul_assoc]
      exact hv
    exact ⟨⟨.pair,⟨coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hd),hl⟩,
      .inr (.inr (coeff_eq_zero_of_natDegree_lt (by omega))),((c.second_ok 2 15 6 h).modBatch pairQ_cert).residual⟩,
      c.projective (.inr ((c.second_ok 2 15 7 (h.trans (by decide))).modBatch paired_cert))⟩

end J2.TwoTwentyEight.Candidate
