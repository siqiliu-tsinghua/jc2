module

public import J2.Eightfold.Screen

/-! # Keeping both original degrees when applying the track filters -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {lo hi : ℕ} {t : Track}

theorem Sieve.Track.survives (ht : t ∈ closedTracks lo hi) (hn : ¬ t.excluded K) :
    t ∈ afterNine lo hi := by
  have hk : ¬ t.known = true := fun e => hn (fun g => known_excludes g.toBranch e)
  have ha : t.axisMarks ≠ [] := fun e => hn (Track.axis_excluded e)
  have hm : t ∈ remaining lo hi := List.mem_filter.mpr ⟨ht,by simp [hk,ha]⟩
  have hh : ¬ t.nine (remaining lo hi) lo hi = true :=
    fun e => hn (fun g => nine_excludes g.centered.toNormal e)
  exact List.mem_filter.mpr ⟨hm,by simp [hh]⟩

theorem MinBad.survivor (h : MinBad P Q) (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ t ∈ afterNine lo hi, ¬ t.excluded K ∧
      P.totalDegree = t.candidate.shape.r*t.candidate.g ∧
      Q.totalDegree = t.candidate.shape.s*t.candidate.g := by
  obtain ⟨U,V,H,z,r,s,A,b,M,B,u,v,D,c,k,path,l,g,hm,he,hf⟩ := h.routed hl hh
  have hn : ¬ (track r s A b M B u v D c k path l).excluded K := by
    intro hx
    apply hx
    simpa only [track,Nat.add_sub_cancel] using g
  exact ⟨_,Track.survives hm hn,hn,he.symm.trans g.degrees.left,hf.symm.trans g.degrees.right⟩

end J2
