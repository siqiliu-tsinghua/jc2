module

public import J2.ThreeEightyNine.Jet.Clock

/-! # From a solution of the normalized system to ten zero rows -/

@[expose] public section
namespace J2.ThreeEightyNine.Jet
open Polynomial Eightfold.Mother Check.Wide

structure Block where
  rw : Rewrites
  loc : Table
  aux : Table
  err : Table

def Block.good (g : Block) (m : ℕ) :=
  g.rw.test m && g.loc.length ≤ 6 && g.aux.length ≤ 12 &&
  readsTest g.rw.rules (fromTable g.loc) m &&
  (errorE (fromTable g.loc) (fromTable g.aux) (fromTable g.err)).all (check 1789 g.rw.rules)

def Block.equations (g : Block) : Poly :=
  atCoeff (fromTable g.aux) 11 :: (List.range 9).map (atCoeff (fromTable g.err))

def combination : Table → Poly → Expr
  | [], _ => []
  | _::_, [] => []
  | a::s, b::t => merge (mul (load a) b) (combination s t)

structure ZeroRows {K : Type*} [Field K] (g : Block) (σ : ℕ → K) (t : K) : Prop where
  rules : Valid σ t g.rw.rules
  rows : ∀ e ∈ g.equations, Means σ t e 0

def assign {K : Type*} (y z w a b c d : K) : ℕ → K
  | 2 => y
  | 3 => z
  | 5 => w
  | 7 => a
  | 11 => b
  | 13 => c
  | _ => d

variable {K : Type*} [Field K] [CharP K 1789] {σ : ℕ → K} {t u v z : K}
  {a b c : Expr} {r : Rules} {n : ℕ}
variable {L W : K[X]} {g : Block} {m : ℕ} {y w : K}

omit [CharP K 1789] in
theorem combo_zero {P : Poly} (h : ∀ e ∈ P, Means σ t e 0) (l : Table) :
    Means σ t (combination l P) 0 := by
  induction l generalizing P with
  | nil => exact .nil
  | cons a l ih =>
    cases P with
    | nil => exact .nil
    | cons b P =>
      obtain ⟨u,hu⟩ := load_ok σ t a
      have hv := (hu.prod (h b List.mem_cons_self)).add
        (ih (fun e he => h e (List.mem_cons_of_mem _ he)))
      rw [mul_zero,zero_add] at hv
      exact hv

theorem Block.location (he : g.good m = true)
    (h : Mixed (m:K) t (σ 2) (σ 3) (σ 5)) :
    ∃ U, Models σ t (fromTable g.loc) U ∧ U.natDegree ≤ 5 ∧
      Reads (m:K) t (σ 2) (σ 3) (σ 5) U := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨U,hU⟩ := table_ok σ t g.loc
  exact ⟨U,hU,hU.degree (by simpa [fromTable] using he.1.1.1.2),
    reads_ok (Rewrites.valid h he.1.1.1.1) hU he.1.2⟩

theorem Block.vanish (he : g.good m = true) (h : Input (m:K) t y z w L W) :
    ∃ σ, ZeroRows g σ t := by
  let τ := assign y z w 0 0 0 0
  obtain ⟨U,_,hu,hu'⟩ := Block.location he (σ:=τ) h.mixed
  obtain ⟨a,b,c,d,hl⟩ := h.lift hu' hu
  let σ := assign y z w a b c d
  obtain ⟨P,hP,hp,hp'⟩ := Block.location he (σ:=σ) h.mixed
  have heq : U = P := by
    obtain ⟨hab,hbc,hca⟩ := split_sites h.sep
    have hd := combine_dvd hab hbc hca
      (hu'.first.agree hp'.first h.sep hab hca.symm)
      (hu'.second.agree hp'.second h.sep hbc hab.symm)
      (hu'.third.agree hp'.third h.sep hca hbc.symm)
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hd
    rw [natDegree_pow,degree_cubic]
    have := natDegree_sub_le U P
    omega
  rw [heq] at hl
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at he
  have hr := Rewrites.valid (σ:=σ) h.mixed he.1.1.1.1
  obtain ⟨V,hV⟩ := table_ok σ t g.aux
  obtain ⟨D,hD⟩ := table_ok σ t g.err
  have hVd := hV.degree (n:=11) (by simpa [fromTable] using he.1.1.2)
  obtain ⟨hj,hd⟩ := h.coefficients hVd (by rw [hl]; exact error_ok hr hP hV hD he.2)
  refine ⟨σ,hr,?_⟩
  intro e he'
  rcases List.mem_cons.mp he' with rfl|he'
  · rw [← hj]
    exact hV.coeff _
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he'
  simpa [hd] using hD.coeff i

theorem ZeroRows.consequence (h : ZeroRows g σ t) (l : Table)
    (ha : Means σ t a u)
    (he : validEq g.rw.rules (combination l g.equations) a = true) : u = 0 :=
  (by_check h.rules (combo_zero h.rows l) ha he).symm

end J2.ThreeEightyNine.Jet
