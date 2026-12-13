module

public import J2.Triple.Auxiliary
public import J2.Local.Slide

/-! # Removing all slopes above the ordinary diagonal -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple

variable {K : Type*} [Field K] {P Q : Plane K} {α p q J : K} {w : Weight} {l : ℕ}

theorem Pair.vertex (h : Pair P Q α p q J) : idx 0 12 ∈ P.support ∧ idx 0 16 ∈ Q.support :=
  ⟨(h.fp.corner (by decide) (by decide : (12:ℤ) = (↑(12:ℕ):ℤ))
      (scaled_degree h.pn α 3) (i := 0)).1,
   (h.fq.corner (by decide) (by decide : (16:ℤ) = (↑(16:ℕ):ℤ))
      (scaled_degree h.qn α 4) (i := 0)).1⟩

theorem Pair.translate (h : Pair P Q α p q J) (hl : 2 ≤ l) (z : K) :
    Pair (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) α p q J := by
  have hb := bound_shiftY (w := inward 5 4) (n := l) (by rw [inward_zero,inward_one]; omega) z
  refine ⟨h.an,h.pn,h.qn,h.jn,?_,?_,?_,h.lowP.subst (bound_x _ _) hb,h.lowQ.subst (bound_x _ _) hb⟩
  · rw [border_subst,h.first]; simp [shiftY,show l ≠ 0 by omega]
  · rw [border_subst,h.second]; simp [shiftY,show l ≠ 0 by omega]
  · rw [localJac_subst_y,h.equation]
    simp [shiftY,x,y]

variable [CharZero K]

theorem Pair.other (h : Pair P Q α p q J) (hw : 0 < w 0) (ha : w 0 < w 1)
    (hp : Level w P 12) : Level w Q 16 := by
  have hq := (outer_bound hw ha (by decide) h.vertex.1 hp h.vertex.2
    (fun _ _ => Nat.zero_le _) (by decide) (h.jbound w) (by norm_num; omega)).1
  simpa only [Nat.cast_zero,zero_mul,zero_add] using hq

theorem Pair.other_diag (h : Pair P Q α p q J) (hp : Bound ordinary P 12) :
    Bound ordinary Q 16 := by
  have hb : Level (dir 17 18) P 12 := by
    intro d hd
    have h₁ := hp d hd
    rw [wt_ordinary,degree_pair] at h₁
    rw [wt_dir,dir_one]
    omega
  have hq := h.other (by decide) (by decide) hb
  intro d hd
  have h₁ := hq d hd
  rw [wt_dir,dir_one] at h₁
  rw [wt_ordinary,degree_pair]
  omega

variable [IsAlgClosed K]

theorem Pair.pure (h : Pair P Q α p q J) (hw : 0 < w 0) (ha : w 0 < w 1)
    (hp : Level w P 12) : ∃ z : K, PureRow w P 12 z := by
  have hq := h.other hw ha hp
  have he : dir (w 0) (w 1) = w := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl <;> simp
  obtain ⟨R,f,hr,hf,hj⟩ := h.aux ha.le
    (by rw [he]; exact hp) (by rw [he]; exact hq)
  rw [he] at hj
  obtain ⟨hd,ht⟩ := hr.corner (i := 25) (by decide) (by decide) hf
  obtain ⟨hb,hs⟩ := outer_bound hw ha (by decide) h.vertex.1 hp hd ht (by decide) hj
    (by norm_num; omega)
  have htp := top_of_mem hp h.vertex.1 (by simp [wt_pair])
  have htr := top_of_mem hb hd (by simp [wt_pair])
  exact hs.pure (by decide) (htp.faceCol_ne hw.ne') (htr.faceCol_ne hw.ne')
    (hp.faceCol_degree h.vertex.1 hw (hw.trans ha)) (by decide)

theorem Pair.lower (h : Pair P Q α p q J) (hl : 1 ≤ l)
    (hp : Level (dir 1 l) P 12) :
    ∃ U V : Plane K, Pair U V α p q J ∧ Bound ordinary U 12 ∧ Bound ordinary V 16 := by
  induction l,hl using Nat.le_induction generalizing P Q with
  | base =>
    have he : dir 1 (↑(1:ℕ)) = ordinary := by funext i; simp [dir,ordinary]
    rw [he] at hp
    exact ⟨P,Q,h,hp,h.other_diag hp⟩
  | succ n hn ih =>
    obtain ⟨z,hz⟩ := h.pure (by simp) (by rw [dir_zero,dir_one]; omega) hp
    obtain ⟨hb,hm⟩ := hz.translate hp (by simp) (n := n+1) (by simp)
    have hh := h.translate (show 2 ≤ n+1 by omega) z
    refine ih hh (advance hb hm (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu ht h₁
    apply hh.pure _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

end J2.Triple
