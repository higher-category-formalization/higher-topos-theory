module

public import HigherToposTheory.Chapter7.VerdierMarkedSource
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import LeanFormalizations.Quasicategories.FinalObjects
public import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Filtered.Connected
import all HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment

/-!
# The marked index and the ordinary component overcategory

The split resolutions of the actual strict lift objects retain acyclic
projections. This gives a common strict triangle for two marks and shows
that forgetting a mark's strict representative is initial in the ordinary
component overcategory.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (boundaryOneOfVertices boundaryOneOfVertices_face)
open LeanFormalizations.Quasicategories.EnrichedOver
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false

namespace HigherToposTheory.VerdierClasses

open HypercoverFiniteRefinement HypercoverIndex SplitHypercoverResolution StrictLocalLifting
open LocalModelStructure

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {V : Index A}

local instance : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
  diagramSimplicialEnrichment Cᵒᵖ

private abbrev strictMap {a b : Index A} (f : a.obj.left ⟶ b.obj.left)
    (hf : f ≫ b.obj.hom = a.obj.hom) : a ⟶ b :=
  ObjectProperty.homMk (Over.homMk f hf)

/-- The point in the fiber corresponding to an original strict map. -/
private abbrev vertexMap {a b : Index A} (f : a ⟶ b) :
    (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] b) :=
  SSet.yonedaEquiv.symm (vertexEquiv a b f)

private theorem familyEquiv_vertex {a b : Index A} (f : a ⟶ b) :
    (familyEquiv a b Δ[0] (vertexMap f)).val =
      presheafTensorFst a.obj.left Δ[0] ≫ f.hom.left := by
  have hvertex : vertexMap f = (stdSimplex.isTerminalObj₀.uniqueUpToIso
      isTerminalTensorUnit).hom ≫ (fibers X).point f.hom := by
    simp only [vertexMap, vertexEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  change simplicialPresheafMappingHomEquiv _ _ _ (vertexMap f ≫ inclusion a b) = _
  rw [hvertex, Category.assoc, show (fibers X).point f.hom ≫ inclusion a b = eHomEquiv SSet.{u} f.hom.left
    from Fibers.point_ι _ _]
  apply NatTrans.ext
  funext T
  ext n x
  rfl

/-- The component of the zero-simplex given by the original strict map. -/
abbrev componentMap {a b : Index A} (f : a ⟶ b) :
    of.{u} a ⟶ of.{u} b :=
  homMk (vertexEquiv a b f)

private theorem vertexEquiv_apply {a b : Index A} (f : a ⟶ b) :
    vertexEquiv a b f = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit := rfl

theorem componentMap_id (a : Index A) : componentMap (𝟙 a) = 𝟙 (of.{u} a) := by
  rw [componentMap, vertexEquiv_apply, eHomEquiv_id, homMk_id]

theorem componentMap_comp {a b c : Index A} (f : a ⟶ b) (g : b ⟶ c) :
    componentMap (f ≫ g) = componentMap f ≫ componentMap g := by
  simp only [componentMap, homMk_comp, vertexEquiv_apply, eHomEquiv_comp]
  rfl

theorem componentMap_surjective (a b : Index A) :
    Function.Surjective (componentMap (a := a) (b := b)) :=
  (homMk_surjective a b).comp (vertexEquiv a b).surjective

/-- An actual cylinder in the fixed-augmentation slice identifies its two endpoint components. -/
private theorem componentMap_eq_of_interval {a b : Index A} (f g : a ⟶ b)
    (ℓ : presheafTensor a.obj.left Δ[1] ⟶ b.obj.left)
    (hover : ℓ ≫ b.obj.hom = presheafTensorFst a.obj.left Δ[1] ≫ a.obj.hom)
    (h₀ : presheafTensorMapRight a.obj.left (SSet.stdSimplex.δ (1 : Fin 2)) ≫ ℓ =
      presheafTensorFst a.obj.left Δ[0] ≫ f.hom.left)
    (h₁ : presheafTensorMapRight a.obj.left (SSet.stdSimplex.δ (0 : Fin 2)) ≫ ℓ =
      presheafTensorFst a.obj.left Δ[0] ≫ g.hom.left) :
    componentMap f = componentMap g := by
  let h := (familyEquiv a b Δ[1]).symm ⟨ℓ, hover⟩
  have endpoint (i : Fin 2) (k : a ⟶ b)
      (hk : presheafTensorMapRight a.obj.left (SSet.stdSimplex.δ i) ≫ ℓ =
        presheafTensorFst a.obj.left Δ[0] ≫ k.hom.left) :
      SSet.stdSimplex.δ i ≫ h = vertexMap k := by
    apply (familyEquiv a b Δ[0]).injective
    apply Subtype.ext
    rw [familyEquiv_parameter, familyEquiv_vertex]
    simpa only [h, Equiv.apply_symm_apply] using hk
  have edge (i : Fin 2) (k : a ⟶ b) (hk : SSet.stdSimplex.δ i ≫ h = vertexMap k) :
      (a ⟶[SSet.{u}] b).δ i (SSet.yonedaEquiv h) = vertexEquiv a b k := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hk, Equiv.apply_symm_apply]
  exact SSet.π₀.sound (Edge.mk (SSet.yonedaEquiv h)
    (edge 1 _ (endpoint 1 _ h₀)) (edge 0 _ (endpoint 0 _ h₁)))

/-- The ordinary overcategory at the chosen stage in the actual component index. -/
abbrev OverV (V : Index A) := Over (of.{u} V)

section Refinement

variable {F G : Cᵒᵖ ⥤ SSet.{u}} {a : Index A}

/-- The mounted refinement can be chosen strictly local acyclic over its original source. -/
theorem exists_acyclic_refinement {K L : SSet.{u}} (i : K ⟶ L) [Mono i] [L.Finite]
    {f : F ⟶ G} (hf : StrictLocalAcyclic J f)
    (top : presheafTensor a.obj.left K ⟶ F) (bot : presheafTensor a.obj.left L ⟶ G)
    (sq : top ≫ f = presheafTensorMapRight a.obj.left i ≫ bot) :
    ∃ (w : Index A) (r : w ⟶ a) (h : presheafTensor w.obj.left L ⟶ F),
      StrictLocalAcyclic J r.hom.left ∧
      presheafTensorMapRight w.obj.left i ≫ h = presheafTensorMapLeft r.hom.left K ≫ top ∧
      h ≫ f = presheafTensorMapLeft r.hom.left L ≫ bot := by
  let B := refinementObject top bot sq
  let p := refinementProj top bot sq
  have hp : StrictLocalAcyclic J p := strictLocalAcyclic_refinementProj J top bot sq hf
  let w := ofAugmentation A (toBase B ≫ p ≫ a.obj.hom)
    (A.ofSplit _ (isSplitHypercover_toBase_comp J _ (hp.comp (A.isHypercover _ a.property).1)))
  let r : w ⟶ a := strictMap (toBase B ≫ p) (Category.assoc _ _ _)
  exact ⟨w, r, liftOfMap top bot sq (toBase B),
    (strictLocalAcyclic_toBase J).comp hp, liftOfMap_spec top bot sq (toBase B)⟩

/-- Two maps over an arbitrary presheaf into an acyclic target admit an
interval over that base after an acyclic split refinement. -/
theorem exists_acyclic_interval {b : Index A} (s t : a.obj.left ⟶ b.obj.left)
    {p : b.obj.left ⟶ G} (hp : StrictLocalAcyclic J p) (e : s ≫ p = t ≫ p) :
    ∃ (w : Index A) (r : w ⟶ a) (H : presheafTensor w.obj.left Δ[1] ⟶ b.obj.left),
      StrictLocalAcyclic J r.hom.left ∧
      H ≫ p = presheafTensorFst w.obj.left Δ[1] ≫ r.hom.left ≫ s ≫ p ∧
      presheafTensorMapRight w.obj.left (stdSimplex.δ (1 : Fin 2)) ≫ H =
        presheafTensorFst w.obj.left Δ[0] ≫ r.hom.left ≫ s ∧
      presheafTensorMapRight w.obj.left (stdSimplex.δ (0 : Fin 2)) ≫ H =
        presheafTensorFst w.obj.left Δ[0] ≫ r.hom.left ≫ t := by
  let k (f : a.obj.left ⟶ b.obj.left) : (Δ[0] : SSet.{u}) ⟶ _ :=
    SSet.yonedaEquiv.symm (simplicialPresheafMappingVertexEquiv _ _ f)
  let top := simplicialPresheafMappingHomEquiv a.obj.left b.obj.left _
    (boundaryOneOfVertices (simplicialPresheafMappingVertexEquiv _ _ s)
      (simplicialPresheafMappingVertexEquiv _ _ t))
  let bot := presheafTensorFst a.obj.left Δ[1] ≫ s ≫ p
  have end_eq (i : Fin 2) :
      presheafTensorMapRight a.obj.left (SSet.boundary.ι i) ≫ top =
        presheafTensorFst a.obj.left Δ[0] ≫ (if i = 0 then t else s) := by
    have hface := boundaryOneOfVertices_face (k s) (k t) i
    simp only [k, Equiv.apply_symm_apply] at hface
    rw [show top = _ from rfl]
    rw [← simplicialPresheafMappingHomEquiv_parameter, hface]
    split <;> rw [← simplicialPresheafMappingVertexEquiv_apply] <;> rfl
  have endpoint_ext {Y : Cᵒᵖ ⥤ SSet.{u}}
      (f g : presheafTensor a.obj.left (∂Δ[1] : SSet.{u}) ⟶ Y)
      (he : ∀ i, presheafTensorMapRight a.obj.left (SSet.boundary.ι i) ≫ f =
        presheafTensorMapRight a.obj.left (SSet.boundary.ι i) ≫ g) : f = g := by
    apply (simplicialPresheafMappingHomEquiv a.obj.left Y (∂Δ[1] : SSet.{u})).symm.injective
    apply SSet.boundary.hom_ext
    intro i
    apply (simplicialPresheafMappingHomEquiv a.obj.left Y Δ[0]).injective
    simpa only [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply] using he i
  have sq : top ≫ p = presheafTensorMapRight a.obj.left (SSet.boundary 1).ι ≫ bot := by
    apply endpoint_ext
    intro i
    rw [← Category.assoc _ top, end_eq]
    have hconst : presheafTensorMapRight a.obj.left (SSet.boundary.ι i) ≫
          presheafTensorMapRight a.obj.left (SSet.boundary 1).ι ≫ bot =
        presheafTensorFst a.obj.left Δ[0] ≫ s ≫ p := by
      apply NatTrans.ext
      funext T
      ext n z
      rfl
    rw [hconst, Category.assoc]
    split
    · rw [e]
    · rfl
  obtain ⟨w, r, H, hr, hleft, hright⟩ :=
    exists_acyclic_refinement (SSet.boundary 1).ι hp top bot sq
  have hends (i : Fin 2) :
      presheafTensorMapRight w.obj.left (stdSimplex.δ i) ≫ H =
        presheafTensorFst w.obj.left Δ[0] ≫ r.hom.left ≫ (if i = 0 then t else s) := by
    calc
      _ = presheafTensorMapRight w.obj.left (SSet.boundary.ι i) ≫
          presheafTensorMapRight w.obj.left (SSet.boundary 1).ι ≫ H := by
        rw [← SSet.boundary.ι_ι]
        rfl
      _ = presheafTensorMapLeft r.hom.left Δ[0] ≫
          presheafTensorMapRight a.obj.left (SSet.boundary.ι i) ≫ top := by
        rw [hleft]
        rfl
      _ = _ := by rw [end_eq]; rfl
  refine ⟨w, r, H, hr, ?_, ?_, ?_⟩
  · rw [hright]
    rfl
  · simpa only [show (1 : Fin 2) ≠ 0 by decide, ite_false] using hends 1
  · simpa only [ite_true] using hends 0


end Refinement

private theorem pullback_fst_acyclic {A B P : Cᵒᵖ ⥤ SSet.{u}}
    (f : A ⟶ P) {g : B ⟶ P} (hg : StrictLocalAcyclic J g) :
    StrictLocalAcyclic J (pullback.fst f g) :=
  StrictLocalAcyclic.of_isPullback
    (fun T => ((IsPullback.of_hasPullback f g).flip.map ((evaluation _ _).obj T))) hg

private theorem pullback_snd_acyclic {A B P : Cᵒᵖ ⥤ SSet.{u}}
    {f : A ⟶ P} (g : B ⟶ P) (hf : StrictLocalAcyclic J f) :
    StrictLocalAcyclic J (pullback.snd f g) :=
  StrictLocalAcyclic.of_isPullback
    (fun T => ((IsPullback.of_hasPullback f g).map ((evaluation _ _).obj T))) hf

/-- A common split refinement of two acyclic maps preserves both acyclic
projections and the strict triangle over their common presheaf. -/
theorem exists_acyclic_joint {a b : Index A} {P : Cᵒᵖ ⥤ SSet.{u}}
    {p : a.obj.left ⟶ P} {q : b.obj.left ⟶ P} {π : P ⟶ representableSSet X}
    (hp : StrictLocalAcyclic J p) (hq : StrictLocalAcyclic J q)
    (ep : p ≫ π = a.obj.hom) (eq : q ≫ π = b.obj.hom) :
    ∃ (w : Index A) (r : w ⟶ a) (s : w ⟶ b),
      StrictLocalAcyclic J r.hom.left ∧ StrictLocalAcyclic J s.hom.left ∧
      r.hom.left ≫ p = s.hom.left ≫ q := by
  let P' := pullback p q
  let r := toBase P' ≫ pullback.fst p q
  let s := toBase P' ≫ pullback.snd p q
  have hr : StrictLocalAcyclic J r := (strictLocalAcyclic_toBase J).comp (pullback_fst_acyclic p hq)
  have hs : StrictLocalAcyclic J s := (strictLocalAcyclic_toBase J).comp (pullback_snd_acyclic q hp)
  have hcomm : r ≫ p = s ≫ q := by
    dsimp only [r, s]
    rw [Category.assoc, Category.assoc, pullback.condition]
  let w := ofAugmentation A (toBase P' ≫ pullback.fst p q ≫ a.obj.hom)
    (A.ofSplit _ (isSplitHypercover_toBase_comp J _
      ((pullback_fst_acyclic p hq).comp (A.isHypercover _ a.property).1)))
  let r' : w ⟶ a := strictMap r (Category.assoc _ _ _)
  have h : s ≫ b.obj.hom = w.obj.hom := by
    rw [← eq, ← Category.assoc, ← hcomm, Category.assoc, ep]
    exact Category.assoc _ _ _
  exact ⟨w, r', strictMap s h, hr, hs, hcomm⟩

/-- Equalization in components can retain an acyclic refinement of the source. -/
theorem exists_acyclic_component_equalizer {a b : Index A} (f g : a ⟶ b) :
    ∃ (w : Index A) (r : w ⟶ a), StrictLocalAcyclic J r.hom.left ∧
      componentMap (r ≫ f) = componentMap (r ≫ g) := by
  obtain ⟨w, r, H, hr, hbase, h₀, h₁⟩ := exists_acyclic_interval
    f.hom.left g.hom.left ((A.isHypercover _ b.property).1) ((Over.w f.hom).trans (Over.w g.hom).symm)
  refine ⟨w, r, hr, componentMap_eq_of_interval (r ≫ f) (r ≫ g) H ?_ ?_ ?_⟩
  · rw [hbase, Over.w f.hom, Over.w r.hom]
  · simpa only [show (r ≫ f).hom.left = r.hom.left ≫ f.hom.left from rfl,
      Category.assoc] using h₀
  · simpa only [show (r ≫ g).hom.left = r.hom.left ≫ g.hom.left from rfl,
      Category.assoc] using h₁

/-- A strict marked triangle is sent to its triangle of components. -/
@[expose] def markedToComponents (V : Index A) : Marked V ⥤ OverV V where
  obj a := Over.mk (componentMap (mark a))
  map {a b} f := Over.homMk (componentMap f.hom.left) (by
    change componentMap f.hom.left ≫ componentMap (mark b) = componentMap (mark a)
    rw [← componentMap_comp, Over.w f.hom])
  map_id a := by
    ext
    exact componentMap_id a.obj.left
  map_comp f g := by
    ext
    exact componentMap_comp f.hom.left g.hom.left

theorem marked_joint (a b : Marked V) :
    ∃ (w : Marked V), Nonempty (w ⟶ a) ∧ Nonempty (w ⟶ b) := by
  obtain ⟨w, r, s, hr, _, h⟩ := exists_acyclic_joint a.property b.property
    (Over.w (mark a).hom) (Over.w (mark b).hom)
  let w' := marked (r ≫ mark a) (hr.comp a.property)
  let r' : w' ⟶ a := ObjectProperty.homMk (Over.homMk r rfl)
  have hs : s ≫ mark b = r ≫ mark a :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.symm)
  exact ⟨w', ⟨r'⟩, ⟨ObjectProperty.homMk (Over.homMk s hs)⟩⟩

private theorem marked_comma_nonempty (d : OverV V) :
    Nonempty (CostructuredArrow (markedToComponents V) d) := by
  let D : Index A := d.left
  obtain ⟨f, hf⟩ := componentMap_surjective D V d.hom
  obtain ⟨w, r, s, _, hs, _⟩ := exists_acyclic_joint (A.isHypercover _ D.property).1 (A.isHypercover _ V.property).1
    (Category.comp_id _) (Category.comp_id _)
  obtain ⟨z, t, ht, e⟩ := exists_acyclic_component_equalizer (r ≫ f) s
  let z' := marked (t ≫ s) (ht.comp hs)
  have h : componentMap (t ≫ r) ≫ d.hom = componentMap (mark z') := by
    rw [← hf, ← componentMap_comp, Category.assoc]
    exact e
  exact ⟨CostructuredArrow.mk (Y := z') (Over.homMk (componentMap (t ≫ r)) h)⟩

/-- Every comma for the forgetful functor is connected through strict marked
refinements. The component equalization preserves the acyclic mark. -/
theorem markedToComponents_initial (V : Index A) : (markedToComponents V).Initial where
  out d := by
    let := marked_comma_nonempty d
    apply IsConnected.of_constant_of_preserves_morphisms
    intro α F h p q
    let D : Index A := d.left
    obtain ⟨f, hf⟩ := componentMap_surjective p.left.obj.left D p.hom.left
    obtain ⟨g, hg⟩ := componentMap_surjective q.left.obj.left D q.hom.left
    obtain ⟨w, ⟨r⟩, ⟨s⟩⟩ := marked_joint p.left q.left
    obtain ⟨z, t, ht, he⟩ :=
      exists_acyclic_component_equalizer (r.hom.left ≫ f) (s.hom.left ≫ g)
    let z' := marked (t ≫ mark w) (ht.comp w.property)
    let t' : z' ⟶ w := ObjectProperty.homMk (Over.homMk t rfl)
    have same : (markedToComponents V).map (t' ≫ r) ≫ p.hom =
        (markedToComponents V).map (t' ≫ s) ≫ q.hom := by
      apply Over.OverMorphism.ext
      change componentMap (t ≫ r.hom.left) ≫ p.hom.left =
        componentMap (t ≫ s.hom.left) ≫ q.hom.left
      rw [← hf, ← hg, ← componentMap_comp, ← componentMap_comp,
        Category.assoc, Category.assoc]
      exact he
    let o := CostructuredArrow.mk ((markedToComponents V).map (t' ≫ r) ≫ p.hom)
    have hp : o ⟶ p := CostructuredArrow.homMk (t' ≫ r) rfl
    have hq : o ⟶ q := CostructuredArrow.homMk (t' ≫ s) same.symm
    exact (h hp).symm.trans (h hq)

end

end HigherToposTheory.VerdierClasses
