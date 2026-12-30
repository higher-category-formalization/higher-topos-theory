module

public import HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
public import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Maps into `Cat∞ˡᵉˣ`

[HTT Definition 6.3.4.3, p. 611](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=629).
For the subcategory `Cat∞ˡᵉˣ ⊆ Cat∞` of `LeftExactInfinityCategories` (`catInfinityLex`), a map
`χ : B → Cat∞` factors through `Cat∞ˡᵉˣ` exactly when it carries every vertex to an ∞-category
admitting finite limits and every edge to a functor preserving finite limit diagrams
(`factorsThrough_catInfinityLex_iff`). The namespace `CatEdge` records the functors classified by
the edges and triangles of `Cat∞` used in the proof of HTT Lemma 6.3.4.4.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (lift)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.FiniteLimitColimit

open LeftExactInfinityCategories (simplexEdgeFunctor mem_catInfinityLex_obj
  mem_catInfinityLex_obj_zero)

-- `catInfinityLex` is the subcategory `Cat∞ˡᵉˣ ⊆ Cat∞` of HTT Definition 6.3.4.3, as
-- formalized in `LeftExactInfinityCategories`.
export LeftExactInfinityCategories (catInfinityLex)

noncomputable section

namespace CatEdge

open catInfinity

abbrev edgeSource (e : (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u}) :
    SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e))

abbrev edgeTarget (e : (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u}) :
    SmallQuasicategory.{u} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e))

/-- The original functor represented by an edge of the Book Cat∞. -/
def edgeFunctor (e : (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u}) :
    (edgeSource e).val ⟶ (edgeTarget e).val :=
  catInfinity.edgeEquiv _ _ ⟨e, rfl, rfl⟩

private abbrev U := SSet.uliftFunctor.{v,u}

private instance : PreservesFiniteLimits U.{u,v} := by
  unfold U SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

private theorem lift_coherentCylinder_endpoint (X : SSet.{u})
    (a : coherentIso.{u} _⦋0⦌) (b : coherentIso.{max u v} _⦋0⦌)
    (ha : (liftCoherentIso.{u,v}).hom.app (op ⦋0⦌) (ULift.up a) = b) :
    U.{u,v}.map (lift (𝟙 X) (SSet.const a)) ≫
      ((Functor.Monoidal.μIso U.{u,v} X coherentIso.{u}).inv ≫ (𝟙 _ ⊗ₘ (liftCoherentIso.{u,v}).hom)) =
      lift (𝟙 _) (SSet.const b) := by
  let T := liftCoherentIso.{u,v}
  change U.{u,v}.map (lift (𝟙 X) (SSet.const a)) ≫ Functor.OplaxMonoidal.δ U X coherentIso.{u} ≫
    (𝟙 _ ⊗ₘ T.hom) = _
  rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) = _
    let k : op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
    let a' : (U.{u,v}.obj coherentIso.{u}).obj (op ⦋0⦌) := ULift.up a
    have h := ConcreteCategory.congr_hom (T.hom.naturality k) a'
    change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) =
      (coherentIso.{max u v}.map k) (T.hom.app (op ⦋0⦌) a') at h
    exact h.trans (congrArg (fun y ↦ (coherentIso.{max u v}.map k) y) ha)

private theorem areHomotopic_ulift_iff {X Y : SSet.{u}} [Y.Quasicategory] (f g : X ⟶ Y) :
    AreHomotopic (U.{u,v}.map f) (U.{u,v}.map g) ↔ AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, areHomotopic_iff_functionSpaceIsoClass_eq]
  refine ⟨?_, fun h ↦ functionSpaceIsoClass_ulift_eq h⟩
  intro h
  let : (U.{u,v}.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let T := (Functor.Monoidal.μIso U.{u,v} X coherentIso.{u}).symm ≪≫ (Iso.refl _ ⊗ᵢ liftCoherentIso.{u,v})
  let ff := fullyFaithfulSSetULift.{u,v}
  let R : X ⊗ coherentIso.{u} ⟶ Y := ff.preimage (T.hom ≫ H)
  have hR : U.{u,v}.map R = T.hom ≫ H := ff.map_preimage _
  have hT₀ : U.{u,v}.map (lift (𝟙 X) (SSet.const coherentIso.x₀)) ≫ T.hom =
    lift (𝟙 _) (SSet.const coherentIso.x₀) := lift_coherentCylinder_endpoint X coherentIso.x₀ coherentIso.x₀ rfl
  have hT₁ : U.{u,v}.map (lift (𝟙 X) (SSet.const coherentIso.x₁)) ≫ T.hom =
    lift (𝟙 _) (SSet.const coherentIso.x₁) := lift_coherentCylinder_endpoint X coherentIso.x₁ coherentIso.x₁ rfl
  apply functionSpaceIsoClass_eq_of_coherentCylinder R
  · apply ff.map_injective
    rw [U.map_comp, hR, ← Category.assoc, hT₀, h₀]
  · apply ff.map_injective
    rw [U.map_comp, hR, ← Category.assoc, hT₁, h₁]

set_option backward.isDefEq.respectTransparency false in
theorem exists_triangleFunctors (σ : (Δ[2] : SSet.{u+1}) ⟶ catInfinity.{u}) :
    ∃ (C D E : SmallQuasicategory.{u}) (f : C.val ⟶ D.val) (g : D.val ⟶ E.val) (h : C.val ⟶ E.val),
      SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C D).symm f).val ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv D E).symm g).val ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C E).symm h).val ∧
      AreHomotopic h (f ≫ g) := by
  let b := (SSet.boundary 2).ι ≫ σ
  obtain ⟨C, D, E, f, g, h, hf, hg, hh⟩ := catInfinity.exists_boundary_functors b
  have ht := (catInfinity.exists_twoSimplex_iff b hf hg hh).1 ⟨σ, rfl⟩
  obtain ⟨e, he⟩ := ht
  refine ⟨C, D, E, f, g, h, ?_, ?_, ?_, ?_⟩
  · rw [← SSet.boundary.ι_ι, Category.assoc]
    exact hf
  · rw [← SSet.boundary.ι_ι, Category.assoc]
    exact hg
  · rw [← SSet.boundary.ι_ι, Category.assoc]
    exact hh
  let U := SSet.uliftFunctor.{u+1,u}
  let : E.val.Quasicategory := E.property
  let : (U.obj E.val).Quasicategory := (quasicategory_ulift_iff _).2 E.property
  apply (areHomotopic_ulift_iff.{u,u+1} _ _).1
  let := he
  exact ⟨asIso (HomotopyCategory.homMk e)⟩

theorem edgeFunctor_edgeEquiv_iff (P : ∀ {X Y : SSet.{u}}, (X ⟶ Y) → Prop)
    {C D : SmallQuasicategory.{u}} (f : C.val ⟶ D.val) :
    P (edgeFunctor ((catInfinity.edgeEquiv C D).symm f).val) ↔ P f := by
  have h (e : (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u}) (C' D' : SmallQuasicategory.{u})
      (hC : edgeSource e = C') (hD : edgeTarget e = D') :
      P (edgeFunctor e) ↔ P (catInfinity.edgeEquiv C' D' ⟨e, hC, hD⟩) := by
    subst C'
    subst D'
    rfl
  let e := (catInfinity.edgeEquiv C D).symm f
  have hh := h e.val C D e.property.1 e.property.2
  change P (edgeFunctor e.val) ↔ P (catInfinity.edgeEquiv C D e) at hh
  rw [(catInfinity.edgeEquiv C D).apply_symm_apply f] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- The degenerate edge at a vertex is the edge of its identity functor. -/
theorem degenerateEdge_eq_identity (v : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}) :
    let C := catInfinity.vertexEquiv (SSet.yonedaEquiv v)
    stdSimplex.isTerminalObj₀.from Δ[1] ≫ v = ((catInfinity.edgeEquiv C C).symm (𝟙 C.val)).val := by
  let C := catInfinity.vertexEquiv (SSet.yonedaEquiv v)
  let e := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u+1}) ≫ v
  have hC : edgeSource e = C := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
    rw [show stdSimplex.δ (1 : Fin 2) ≫ e = v by
      rw [← Category.assoc, show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]]
  have hD : edgeTarget e = C := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
    rw [show stdSimplex.δ (0 : Fin 2) ≫ e = v by
      rw [← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]]
  let ee : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) C := ⟨e, hC, hD⟩
  have eq : catInfinity.edgeEquiv C C ee = 𝟙 C.val := by
    change homVertexEquiv C C (coherentNerveEdgeEquiv _ _ ee) = _
    apply (homVertexEquiv C C).symm.injective
    rw [Equiv.symm_apply_apply, coherentNerveEdgeEquiv_apply, show
      (homVertexEquiv C C).symm (𝟙 C.val) = SSet.unitHomEquiv _ (eId SSet.{u+1} C) from
      congrArg (SSet.unitHomEquiv _) (homPointEquiv_id C)]
    apply congrArg (SSet.unitHomEquiv _)
    let T := cosimplicialThickening.{u+1}.map (SimplexCategory.σ (0 : Fin 1))
    let R := SSet.yonedaEquiv v
    let a := T.obj coherentIntervalSource
    have ht : T.obj coherentIntervalTarget = a := rfl
    have hR : R.obj a = C := (coherentNerveVertexEquiv_eval R).symm
    have hEq : T.comp SSet.{u+1} R = SSet.yonedaEquiv e := by
      dsimp only [e]
      rw [show stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u+1}) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) from stdSimplex.isTerminalObj₀.hom_ext _ _,
        ← SSet.yonedaEquiv_naturality]
      rfl
    have hcomp := RightMappingComparison.homMap_comp hEq rfl ht hR hR
      ((coherentNerveEdge_source e).symm.trans hC)
      ((coherentNerveEdge_target e).symm.trans hD)
    rw [← hcomp, ← Category.assoc]
    have hFirst : coherentIntervalPathIso.hom ≫ RightMappingComparison.homMap T rfl ht =
        eId SSet.{u+1} a := by
      exact SimplicialThickening.hom_ext_of_subsingleton _ _
    rw [hFirst, RightMappingComparison.homMap, EnrichedFunctor.map_id_assoc]
    have idTransport {b c : catInfinitySimplicial.{u}} (h : b = c) :
        eId SSet.{u+1} b ≫ eqToHom (by rw [h]) = eId SSet.{u+1} c := by
      subst c
      exact Category.comp_id _
    exact idTransport hR
  exact congrArg Subtype.val ((Equiv.eq_symm_apply _).2 eq)

/-- The degenerate edge at a vertex preserves every finite limit. -/
theorem preservesFiniteLimitDiagrams_degenerate (v : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}) :
    PreservesFiniteLimitDiagrams (edgeFunctor (stdSimplex.isTerminalObj₀.from Δ[1] ≫ v)) := by
  rw [degenerateEdge_eq_identity, edgeFunctor_edgeEquiv_iff (fun f ↦ PreservesFiniteLimitDiagrams f)]
  intro K _ q hq
  exact (congrArg (IsLimitDiagram (K := K)) (Category.comp_id q)).mpr hq

theorem edgeSource_edgeEquiv_symm {A B : SmallQuasicategory.{u}} (f : A.val ⟶ B.val) :
    edgeSource ((catInfinity.edgeEquiv A B).symm f).val = A :=
  ((catInfinity.edgeEquiv A B).symm f).property.1

theorem edgeTarget_edgeEquiv_symm {A B : SmallQuasicategory.{u}} (f : A.val ⟶ B.val) :
    edgeTarget ((catInfinity.edgeEquiv A B).symm f).val = B :=
  ((catInfinity.edgeEquiv A B).symm f).property.2

/-- With the first two functors fixed exactly, the third functor of the
given triangle is naturally equivalent to their composite. -/
theorem exists_triangleLongFunctor (σ : (Δ[2] : SSet.{u+1}) ⟶ catInfinity.{u})
    {A B D : SmallQuasicategory.{u}} (f : A.val ⟶ B.val) (g : B.val ⟶ D.val)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A B).symm f).val)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv B D).symm g).val) :
    ∃ h : A.val ⟶ D.val, stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A D).symm h).val ∧
      AreHomotopic h (f ≫ g) := by
  obtain ⟨A', B', D', f', g', h, hf', hg', hh', e⟩ := exists_triangleFunctors σ
  have hff := hf.symm.trans hf'
  have hgg := hg.symm.trans hg'
  have hA := congrArg edgeSource hff
  have hB := congrArg edgeTarget hff
  have hD := congrArg edgeTarget hgg
  simp only [edgeSource_edgeEquiv_symm, edgeTarget_edgeEquiv_symm] at hA hB hD
  subst A'
  subst B'
  subst D'
  have ef := (catInfinity.edgeEquiv A B).symm.injective (Subtype.ext hff)
  have eg := (catInfinity.edgeEquiv B D).symm.injective (Subtype.ext hgg)
  subst f'
  subst g'
  exact ⟨h, hh', e⟩

end CatEdge

/-- The functor of an edge of `Cat∞` preserves finite limit diagrams exactly when the functor
classified by the corresponding 1-simplex is left exact in the sense of HTT Definition 6.3.4.3. -/
theorem preservesFiniteLimitDiagrams_edgeFunctor_iff (s : catInfinity.{u} _⦋1⦌)
    (hA : AdmitsFiniteColimits (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 s)).1.op) :
    PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (SSet.yonedaEquiv.symm s)) ↔
      IsLeftExact (simplexEdgeFunctor s) := by
  have h (g : (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u}) (C' D' : SmallQuasicategory.{u})
      (hC : CatEdge.edgeSource g = C') (hD : CatEdge.edgeTarget g = D') :
      PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor g) ↔
        PreservesFiniteLimitDiagrams (catInfinity.edgeEquiv C' D' ⟨g, hC, hD⟩) := by
    subst C'
    subst D'
    rfl
  let : (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 s)).1.Quasicategory :=
    (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 s)).2
  let : (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 s)).1.Quasicategory :=
    (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 s)).2
  rw [h _ (catInfinity.vertexEquiv (catInfinity.{u}.δ 1 s))
    (catInfinity.vertexEquiv (catInfinity.{u}.δ 0 s))
    (by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ SSet.yonedaEquiv.symm s)) = _
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl)
    (by
      change catInfinity.vertexEquiv (SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ SSet.yonedaEquiv.symm s)) = _
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; rfl),
    isLeftExact_iff_preservesFiniteLimitDiagrams hA]
  rfl

private theorem yonedaEquiv_symm_app {B C : SSet.{u+1}} (χ : B ⟶ C) {n : SimplexCategoryᵒᵖ}
    (s : B.obj n) : SSet.yonedaEquiv.symm (χ.app n s) = SSet.yonedaEquiv.symm s ≫ χ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A map into `Cat∞` factors through `Cat∞ˡᵉˣ` exactly when it carries every vertex to an
∞-category with finite limits and every edge to a functor preserving finite limit diagrams. -/
theorem factorsThrough_catInfinityLex_iff {B : SSet.{u+1}} (χ : B ⟶ catInfinity.{u}) :
    (∃ f : B ⟶ (catInfinityLex.{u} : SSet.{u+1}), f ≫ catInfinityLex.{u}.ι = χ) ↔
      (∀ v : (Δ[0] : SSet.{u+1}) ⟶ B,
        AdmitsFiniteColimits (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val.op) ∧
      ∀ e : (Δ[1] : SSet.{u+1}) ⟶ B,
        PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (e ≫ χ)) := by
  have hVert (x : catInfinity.{u} _⦋0⦌) (hx : x ∈ catInfinityLex.{u}.obj (op ⦋0⦌)) :
      AdmitsFiniteColimits (catInfinity.vertexEquiv x).val.op :=
    (mem_catInfinityLex_obj_zero x).1 hx
  have hEdge (s : catInfinity.{u} _⦋1⦌) (hs : s ∈ catInfinityLex.{u}.obj (op ⦋1⦌)) :
      PreservesFiniteLimitDiagrams (CatEdge.edgeFunctor (SSet.yonedaEquiv.symm s)) := by
    obtain ⟨hv, he⟩ := (mem_catInfinityLex_obj s).1 hs
    refine (preservesFiniteLimitDiagrams_edgeFunctor_iff s (hv (SimplexCategory.δ 1))).2 ?_
    have := he (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id, types_id_apply] at this
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun v ↦ hVert _ (SSet.yonedaEquiv (v ≫ f)).2, fun e ↦ ?_⟩
    have := hEdge _ (SSet.yonedaEquiv (e ≫ f)).2
    have hk : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ f)).1 = e ≫ f ≫ catInfinityLex.{u}.ι := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rwa [hk] at this
  · rintro ⟨hv, he⟩
    have hRange : Subcomplex.range χ ≤ catInfinityLex.{u} := by
      rintro n _ ⟨s, rfl⟩
      rw [mem_catInfinityLex_obj]
      refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
      · have := hv (SSet.yonedaEquiv.symm (B.map v.op s))
        rwa [← yonedaEquiv_symm_app, Equiv.apply_symm_apply, NatTrans.naturality_apply] at this
      · have hs := he (SSet.yonedaEquiv.symm (B.map e.op s))
        rw [← yonedaEquiv_symm_app, NatTrans.naturality_apply] at hs
        have hA : AdmitsFiniteColimits (catInfinity.vertexEquiv
            (catInfinity.{u}.δ 1 (catInfinity.{u}.map e.op (χ.app n s)))).val.op := by
          have := hv (SSet.yonedaEquiv.symm (B.map (SimplexCategory.δ (1 : Fin 2) ≫ e).op s))
          rwa [← yonedaEquiv_symm_app, Equiv.apply_symm_apply, NatTrans.naturality_apply,
            op_comp, CategoryTheory.Functor.map_comp, types_comp_apply] at this
        exact (preservesFiniteLimitDiagrams_edgeFunctor_iff _ hA).1 hs
    exact ⟨Subcomplex.lift χ hRange, Subcomplex.lift_ι _ _⟩

end
end HigherToposTheory.FiniteLimitColimit
