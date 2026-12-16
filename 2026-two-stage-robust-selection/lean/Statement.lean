import OPR14.Challenge
import OPR14.Joint
import OPR14.Geometric
import OPR14.Accelerated

/-! Four public targets. The distinct-width extension P′ is paper-only. -/
set_option autoImplicit false
namespace OPR14.Statement
open Buckets Scan Relax

theorem reduction : Challenge.H := by
  intro ι κ _ _ X
  exact ⟨Encoding.code_exists X, fun w _ _ ha hb => Encoding.integer_reduction X w ha hb⟩

theorem scan : Challenge.P := by
  intro us g ok hg
  obtain ⟨p,hp,V,hw,hv,least⟩ := game_exact ok hg
  exact ⟨p,hp,V,hw,fun B => ⟨least B,game_mono hv⟩,(observation_policy us g V).mp hv⟩

theorem approximation : Challenge.A := by
  intro us g ε ok size hg he
  exact ⟨game_approximation ok size hg he, Fast.accelerated ok size hg he⟩

theorem sharp_comparison : Challenge.R := by
  refine ⟨?_, fun _ hn => sharp_integer hn⟩
  intro us g ok size hg
  obtain ⟨_,_,V,_,hv,least⟩ := game_exact ok hg
  obtain ⟨L,est⟩ := estimate_exists ok hg
  exact ⟨V,L,fun B => ⟨least B,game_mono hv⟩,est,
    gap ok size hg (Achieves.nonneg hg (achieve_of_game hg hv)) least est.2.1,
    est.2.2 V (of_game hg hv)⟩

end OPR14.Statement
