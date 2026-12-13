module

public import J2.OneNinetySix.Point

/-! # Retaining a nonzero positive-weight coordinate after specialization -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K}
  {c d t D E J : K} {U V : Plane (ResidueField A)} {c' d' t' D' E' : ResidueField A}
  {e : ℕ} {l : List ℕ}

def Reads (P : Plane K) (l : List ℕ) : Prop :=
  ∀ j < l.length, entry P 0 j = (l[j]?.getD 0 : ℕ)

structure Reduced (P Q : Plane K) (c d t D E : K) : Prop
    extends Table P Q c d t D E 129, Fixed P Q where
  hp : Reads P topP
  hq : Reads Q topQ
  live : ∃ i, sample P Q c d t D E i = 1

theorem Shape.integral (g : Shape P e c d) (hl : Face A P l) (he : e ≤ 7)
    (hn : e < l.length)
    (hi : ∀ i : Fin 7, ∀ j : Fin 8, entry P (i.val+1) j.val ∈ A) :
    ∃ U, RedPlane A P U := by
  apply RedPlane.of_entry
  intro i j
  by_cases hz : e < i+j
  · rw [g.off hz]; exact zero_mem _
  by_cases h₀ : i = 0
  · subst i
    exact (hl j (by omega)).mem
  exact (show i-1+1 = i by omega) ▸ hi ⟨i-1,by omega⟩ ⟨j,by omega⟩

theorem Face.read (g : Face A P l) (hu : RedPlane A P U) : Reads U l :=
  fun i hi => (hu.coeff _ _).unique (g i hi)

theorem Shape.reduce (g : Shape P e c d) (hu : RedPlane A P U)
    (hc : Red A c c') (hd : Red A d d') (hn : entry U 0 e ≠ 0) : Shape U e c' d' := by
  have hx := RedPlane.first A
  have hs : RedPlane A (undo c d) (undo c' d') :=
    ((RedPlane.second A).sub ((RedPlane.constant hc).mul (hx.pow 3))).sub
      ((RedPlane.constant hd).mul (hx.pow 2))
  exact ⟨hu.bound g.degree,(hu.substitute hx hs).bound g.reg,hn⟩

theorem Fixed.reduce (g : Fixed P Q) (hu : RedPlane A P U) (hv : RedPlane A Q V) :
    Fixed U V := ⟨hu.zero_entry g.p,hv.zero_entry g.q,hv.zero_entry g.extra⟩

theorem sample_red (hu : RedPlane A P U) (hv : RedPlane A Q V) (hc : Red A c c')
    (hd : Red A d d') (ht : Red A t t') (hD : Red A D D') (hE : Red A E E') (i : Index) :
    Red A (sample P Q c d t D E i) (sample U V c' d' t' D' E' i) := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i
    · exact hc
    · exact hd
    · exact ht
    · exact hD
    · exact hE
  · exact hu.coeff _ _
  · exact hv.coeff _ _

theorem Point.reduce (g : Point A P Q c d t D E J)
    (hi : ∀ i, sample P Q c d t D E i ∈ A) (hl : ∃ i, sample P Q c d t D E i = 1) :
    ∃ (U V : Plane (ResidueField A)) (a b v F G : ResidueField A), Reduced U V a b v F G := by
  obtain ⟨a,ha⟩ := Red.exists_of_mem (show c ∈ A from hi (.inl 0))
  obtain ⟨b,hb⟩ := Red.exists_of_mem (show d ∈ A from hi (.inl 1))
  obtain ⟨v,hv⟩ := Red.exists_of_mem (show t ∈ A from hi (.inl 2))
  obtain ⟨F,hF⟩ := Red.exists_of_mem (show D ∈ A from hi (.inl 3))
  obtain ⟨G,hG⟩ := Red.exists_of_mem (show E ∈ A from hi (.inl 4))
  obtain ⟨U,hU⟩ := g.left.integral g.hp (by decide) (by decide) (fun i j => hi (.inr (false,i,j)))
  obtain ⟨V,hV⟩ := g.right.integral g.hq (by decide) (by decide) (fun i j => hi (.inr (true,i,j)))
  have hP := g.hp.read hU
  have hQ := g.hq.read hV
  refine ⟨U,V,a,b,v,F,G,⟨g.left.reduce hU ha hb ?_,g.right.reduce hV ha hb ?_,?_⟩,
    g.toFixed.reduce hU hV,hP,hQ,?_⟩
  · rw [hP 4 (by decide)]; simp [topP]
  · rw [hQ 7 (by decide)]; simp [topQ]
  · have hs := hU.bracket hV 4 7
    rw [g.source] at hs
    have hx := RedPlane.first A
    have hr : RedPlane A (drift t c d) (drift v a b) :=
      (((RedPlane.second A).sub ((RedPlane.constant hv).mul (hx.pow 4))).add
        ((RedPlane.constant ha).mul (hx.pow 3))).add ((RedPlane.constant hb).mul (hx.pow 2))
    exact hs.unique ((RedPlane.constant g.hj).mul
      (((hr.pow 2).add ((RedPlane.constant hF).mul (hx.pow 8))).add
        ((RedPlane.constant hG).mul (hx.pow 9))))
  obtain ⟨i,he⟩ := hl
  have hr := sample_red hU hV ha hb hv hF hG i
  rw [he] at hr
  exact ⟨i,hr.unique (Red.one A)⟩

theorem Point.normalize [IsAlgClosed K] (g : Point A P Q c d t D E J) (hn : E ≠ 0) :
    ∃ (U V : Plane (ResidueField A)) (a b v F G : ResidueField A), Reduced U V a b v F G := by
  obtain ⟨s,_,hi,i,he⟩ := Good.weighted A (sample P Q c d t D E) weight
    (by rintro (i|⟨_,i,_⟩); · fin_cases i <;> decide
        exact Nat.succ_pos _) ⟨.inl 4,hn⟩
  apply (g.scale s).reduce
  · intro j
    rw [sample_scale]
    exact hi j
  exact ⟨i,(sample_scale _ _ _ _ _ _ _ _ _).trans he⟩

end J2.OneNinetySix
