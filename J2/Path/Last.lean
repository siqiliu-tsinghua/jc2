module

public import J2.Path.Axis
public import J2.Path.Apply

/-! # Screening the closed list with the inherited horizontal lower bound -/

@[expose] public section
namespace J2.Sieve

def Track.axisMarks (t : Track) :=
  t.marks.filter (Opposite.Label.axisTest t.route.step)

theorem Track.axis_excluded {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {t : Track} (he : t.axisMarks = []) : t.excluded K := by
  intro P Q H z h
  obtain ⟨m,hm,hx⟩ := h.axis
  have hm' : m ∈ t.axisMarks := List.mem_filter.mpr ⟨hm,hx⟩
  rw [he] at hm'
  contradiction

end J2.Sieve
