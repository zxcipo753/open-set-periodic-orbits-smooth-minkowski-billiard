module

public import MinkowskiBilliardLean.V3.EquilateralCubic

/-! The sharp second-order return for a positively curved Euclidean example.
The construction works even in dimension two, where the optimal uniform
order requires a different example. -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace MinkowskiBilliard.V3

open Triangle Triangle.Equilateral

theorem equilateral_exact_two {d : ℕ} (hd : 2 ≤ d) {F : Gauge d}
    (hF : SmoothNorm F) (he : (F : V d → ℝ) = norm) :
    ∃ Ω, Domain Ω ∧ Positive Ω ∧ ∃ s ∈ triangles F Ω, ExactOrder F Ω s 2 := by
  obtain ⟨a,b,c,h⟩ := frame_exists hd
  obtain ⟨ht,hp⟩ := table_positive a b c
  have ha := h.step he
  have hb := h.rot.step he
  have hc := h.rot.rot.step he
  rw [table_rot] at hb
  rw [table_rot,table_rot] at hc
  have hs := h.triangle hF he
  obtain ⟨A⟩ := wall_exists hd ht ha.1.1
  obtain ⟨B⟩ := wall_exists hd ht hb.1.1
  obtain ⟨C⟩ := wall_exists hd ht hc.1.1
  have hn := (first_agreement hd hF ht ha hb hc A B C hs).mpr (h.maximal A B C hd hF he)
  refine ⟨_,ht,hp,_,hs,hasCharts_of_table hd hF ht.1 _ ha.1,?_,?_⟩
  · by_contra h₂
    exact h.cubic hF he A B C ((second_agreement hd hF ht ha hb hc A B C hs).mp h₂).2
  intro D φ hφ x hx h0 j hj
  exact vanishing_lift hd hF ht hs hn (hφ.2.2 x hx).1 h0
    ((hφ.1.eventually_mem hx).mono fun _ hy => hφ.2.1 hy) j (by omega)

theorem spatial_sharp {d : ℕ} (hd : 3 ≤ d) : Sharp d := by
  obtain ⟨F,hF,he⟩ := round_exists d
  refine ⟨fun _ => F,fun _ => hF,fun k => ?_,fun _ => ?_⟩
  · unfold JetLimit
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simp [he,hε]
  rw [returnOrder,ite_eq_right (show d ≠ 2 by omega)]
  exact equilateral_exact_two (by omega) hF he

end MinkowskiBilliard.V3
