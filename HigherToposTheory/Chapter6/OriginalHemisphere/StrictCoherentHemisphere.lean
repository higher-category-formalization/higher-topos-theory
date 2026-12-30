module

import all HigherToposTheory.Chapter6.OriginalHemisphere.CoherentHemisphereProbes
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereFamilies
import all HigherToposTheory.Chapter6.OriginalHemisphere.BoundarySphereUniverses
import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderStrictSliceEdges
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport

/-!
Read the strict hemisphere families in the slice enrichment.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option hygiene false

variable {Z T K : SSet.{u}} {A U V : Over Z}

private abbrev familyReorder (B T K : SSet.{u}) : B ⊗ (T ⊗ K) ⟶ K ⊗ (B ⊗ T) :=
  (α_ B T K).inv ≫ (β_ (B ⊗ T) K).hom

/-- A strict family with a fixed base transposes to the actual enriched
mapping simplicial set of the slice. -/
def strictEnrichedFamily
    (g : K ⊗ (A.left ⊗ T) ⟶ U.left)
    (hg : g ≫ U.hom = snd K (A.left ⊗ T) ≫ fst A.left T ≫ A.hom) :
    T ⊗ K ⟶ sliceEnrichedMapping A U :=
  (sliceSimplicialMappingHomEquiv A U _).symm
    (Over.homMk (familyReorder A.left T K ≫ g) (by
      rw [Category.assoc, hg]
      rfl))

private theorem strictEnrichedFamily_restrict {L : SSet.{u}} (j : L ⟶ K)
    (g : K ⊗ (A.left ⊗ T) ⟶ U.left)
    (hg : g ≫ U.hom = snd K (A.left ⊗ T) ≫ fst A.left T ≫ A.hom) :
    (T ◁ j) ≫ strictEnrichedFamily g hg =
      strictEnrichedFamily ((j ▷ (A.left ⊗ T)) ≫ g)
        (by rw [Category.assoc, hg, whiskerRight_snd_assoc]) := by
  unfold strictEnrichedFamily
  rw [← sliceSimplicialMappingHomEquiv_symm_comp_parameter]
  apply congrArg (sliceSimplicialMappingHomEquiv A U (T ⊗ L)).symm
  apply Over.OverMorphism.ext
  rfl

private abbrev postcomposeFamilyPoint (p : U ⟶ V) :
    (sliceEnrichedMapping U V) _⦋0⦌ :=
  ⟨fst U.left (Δ[0] : SSet.{u}) ≫ p.left, by rw [Category.assoc, Over.w]⟩

private def strictEnrichedPostcompose (A : Over Z) (p : U ⟶ V) :
    sliceEnrichedMapping A U ⟶ sliceEnrichedMapping A V :=
  lift (𝟙 _) (SSet.const (postcomposeFamilyPoint p)) ≫ eComp SSet.{u} A U V

private theorem strictEnrichedPostcompose_app (p : U ⟶ V) (n : SimplexCategoryᵒᵖ)
    (s : (sliceEnrichedMapping A U).obj n) :
    ((strictEnrichedPostcompose A p).app n s).val = s.val ≫ p.left := by
  change (SliceParameterizedMap.comp s ((SSet.const (postcomposeFamilyPoint p) :
      sliceEnrichedMapping A U ⟶ sliceEnrichedMapping U V).app n s)).val = _
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

private theorem strictEnrichedFamily_postcompose (p : U ⟶ V)
    (g : K ⊗ (A.left ⊗ T) ⟶ U.left)
    (hg : g ≫ U.hom = snd K (A.left ⊗ T) ≫ fst A.left T ≫ A.hom) :
    strictEnrichedFamily g hg ≫ strictEnrichedPostcompose A p =
      strictEnrichedFamily (g ≫ p.left) (by rw [Category.assoc, Over.w, hg]) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  change ((strictEnrichedPostcompose A p).app n ((strictEnrichedFamily g hg).app n z)).val =
    ((strictEnrichedFamily (g ≫ p.left) _).app n z).val
  rw [strictEnrichedPostcompose_app]
  unfold strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app]
  simp only [Over.homMk_left, Category.assoc]

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X Y : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]

private abbrev preBoundaryObj : KanSlice Z := fibrationObject (p ≫ q)
private abbrev midBoundaryObj : KanSlice Z := fibrationObject q

private def boundaryChartMap : (preBoundaryObj p q).val ⟶ (midBoundaryObj q).val :=
  Over.homMk p rfl

private def strictLowerEnriched (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    T ⊗ Lower i ⟶ sliceEnrichedMapping A.val (preBoundaryObj p q).val :=
  strictEnrichedFamily (strictLowerFamily p q i m) (by
    change strictLowerFamily p q i m ≫ (p ≫ q) = _
    rw [strictLowerFamily_base, hm])

private def strictSphereEnriched (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    T ⊗ Sphere i ⟶ sliceEnrichedMapping A.val (midBoundaryObj q).val :=
  strictEnrichedFamily (strictSphereFamily p q i m) (by
    change strictSphereFamily p q i m ≫ q = _
    rw [strictSphereFamily_base, hm])

private def strictEquatorEnriched (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedEquatorOver p q i)
    (hm : m ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom) :
    T ⊗ Equator i ⟶ sliceEnrichedMapping A.val (preBoundaryObj p q).val :=
  strictEnrichedFamily (strictEquatorFamily p q i m) (by
    change strictEquatorFamily p q i m ≫ (p ≫ q) = _
    rw [strictEquatorFamily_base, hm])

private def strictUpperEnriched (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedEquatorOver p q i)
    (hm : m ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom) :
    T ⊗ Upper i ⟶ sliceEnrichedMapping A.val (midBoundaryObj q).val :=
  strictEnrichedFamily (strictUpperFamily p q i m) (by
    change strictUpperFamily p q i m ≫ q = _
    rw [strictUpperFamily_base, hm])

private theorem strictEnrichedFamily_congr {g h : K ⊗ (A.left ⊗ T) ⟶ U.left}
    (w : g = h) (hg : g ≫ U.hom = snd K (A.left ⊗ T) ≫ fst A.left T ≫ A.hom)
    (hh : h ≫ U.hom = snd K (A.left ⊗ T) ≫ fst A.left T ≫ A.hom) :
    strictEnrichedFamily g hg = strictEnrichedFamily h hh := by
  subst h
  rfl

theorem strictHemisphereEnriched_compatible (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    (T ◁ lowerSphere i) ≫ strictSphereEnriched p q A i m hm =
      strictLowerEnriched p q A i m hm ≫ strictEnrichedPostcompose A.val (boundaryChartMap p q) := by
  unfold strictSphereEnriched strictLowerEnriched
  rw [strictEnrichedFamily_restrict, strictEnrichedFamily_postcompose]
  apply strictEnrichedFamily_congr
  exact (strictLowerFamily_compatible p q i m).symm

/-- The two enriched families of the actual strict boundary are obtained by
restricting the input families, in the same slice over the third space. -/
theorem strictHemisphereEnriched_restriction (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    let m' := m ≫ (strictBoundaryRestriction p q i).left
    let hm' : m' ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom :=
      by rw [Category.assoc, strictBoundaryRestriction_base, hm]
    strictEquatorEnriched p q A i m' hm' = (T ◁ equatorLower i) ≫ strictLowerEnriched p q A i m hm ∧
    strictUpperEnriched p q A i m' hm' = (T ◁ upperSphere i) ≫ strictSphereEnriched p q A i m hm := by
  dsimp only
  constructor
  · unfold strictEquatorEnriched strictLowerEnriched
    rw [strictEnrichedFamily_restrict]
    apply strictEnrichedFamily_congr
    exact (strictBoundaryRestriction_families p q i m).1
  · unfold strictUpperEnriched strictSphereEnriched
    rw [strictEnrichedFamily_restrict]
    apply strictEnrichedFamily_congr
    exact (strictBoundaryRestriction_families p q i m).2

local notation "L" => SSet.uliftFunctor.{u+1,u}
local notation "Chart" => lifted.{u,u+1} (KanSlice Z)

private def liftEnrichedFamily {T K H : SSet.{u}} {K' : SSet.{u+1}}
    (d : L.obj K ≅ K') (m : T ⊗ K ⟶ H) : L.obj T ⊗ K' ⟶ L.obj H :=
  (L.obj T ◁ d.inv) ≫ Functor.LaxMonoidal.μ L T K ≫ L.map m

private theorem liftEnrichedFamily_restrict {T K M H : SSet.{u}} {K' M' : SSet.{u+1}}
    (e : L.obj K ≅ K') (d : L.obj M ≅ M') (j : M ⟶ K) (j' : M' ⟶ K')
    (h : L.map j ≫ e.hom = d.hom ≫ j') (m : T ⊗ K ⟶ H) :
    (L.obj T ◁ j') ≫ liftEnrichedFamily e m = liftEnrichedFamily d ((T ◁ j) ≫ m) := by
  have h' : j' ≫ e.inv = d.inv ≫ L.map j := by
    apply (cancel_epi d.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  unfold liftEnrichedFamily
  rw [← whiskerLeft_comp_assoc, h', whiskerLeft_comp_assoc,
    Functor.map_comp]
  have hμ := Functor.LaxMonoidal.μ_natural L (𝟙 T) j
  rw [show L.map (𝟙 T) = 𝟙 (L.obj T) from CategoryTheory.Functor.map_id L T, id_tensorHom] at hμ
  rw [reassoc_of% hμ]
  rfl

private theorem strictSliceNerveEdge_point {A U : KanSlice Z} (f : A.val ⟶ U.val) :
    coherentNerveEdgeEquiv (C := Chart) A U (strictSliceNerveEdge f) =
      ULift.up (postcomposeFamilyPoint f) := by
  rw [strictSliceNerveEdge, coherentNerveEdgeOfPoint_eq,
    Equiv.apply_symm_apply, liftPointEquiv_apply]
  change ULift.up (SSet.unitHomEquiv _ (strictOverPoint f)) = _
  rw [strictOverPoint, Equiv.apply_symm_apply]

private theorem liftEnrichedPostcompose {A U V : KanSlice Z} (f : U.val ⟶ V.val) :
    L.map (strictEnrichedPostcompose A.val f) =
      probePostcompose (V := Chart) (A := A)
        (SSet.const (coherentNerveEdgeEquiv U V (strictSliceNerveEdge f))) := by
  rw [strictSliceNerveEdge_point]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  change ULift.up ((eComp SSet.{u} A.val U.val V.val).app d
      (s, (SSet.const (postcomposeFamilyPoint f) : (Δ[0] : SSet.{u}) ⟶ _).app d
        ((SSet.stdSimplex.isTerminalObj₀.from _).app d s))) = _
  unfold probePostcompose
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  let w := (SSet.const (postcomposeFamilyPoint f) : (Δ[0] : SSet.{u}) ⟶ _).app d
    ((SSet.stdSimplex.isTerminalObj₀.from (sliceEnrichedMapping A.val U.val)).app d s)
  change ULift.up ((eComp SSet.{u} A.val U.val V.val).app d (s, w)) =
    ((Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u} A.val U.val V.val)).app d
      (ULift.up s, ULift.up w))
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  rfl

/-- The coherent restriction in the common Kan chart acts on the strict
families of the actual printed pullbacks. Its indexing shapes are the
same hemispheres and equator as in the native construction. -/
theorem strictCoherentHemisphere_restriction
    {D : SSet.{u+1}} (J : nerve Z ⟶ D) (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    let e := strictSliceNerveEdge (boundaryChartMap p q)
    let l := liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm)
    let g := liftEnrichedFamily (equatorUniverseIso (i + 1)) (strictSphereEnriched p q A i m hm)
    let m' := m ≫ (strictBoundaryRestriction p q i).left
    let hm' : m' ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom :=
      by rw [Category.assoc, strictBoundaryRestriction_base, hm]
    let l' := liftEnrichedFamily (equatorUniverseIso i) (strictEquatorEnriched p q A i m' hm')
    let g' := liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌) (strictUpperEnriched p q A i m' hm')
    ∃ (w : (L.obj T ◁ lowerSphere i) ≫ g =
      l ≫ probePostcompose (V := Chart) (A := A) (SSet.const (coherentNerveEdgeEquiv _ _ e)))
      (w' : (L.obj T ◁ equatorUpper i) ≫ g' =
        l' ≫ probePostcompose (V := Chart) (A := A) (SSet.const (coherentNerveEdgeEquiv _ _ e))),
      coherentHemisphereSource J e i l g w ≫ fatHemisphereRestriction (chartArrow J e) i =
        coherentHemisphereTarget J e i l' g' w' := by
  dsimp only
  let e := strictSliceNerveEdge (boundaryChartMap p q)
  let l := strictLowerEnriched p q A i m hm
  let g := strictSphereEnriched p q A i m hm
  have hw : (L.obj T ◁ lowerSphere i) ≫ liftEnrichedFamily (equatorUniverseIso (i + 1)) g =
      liftEnrichedFamily (lowerUniverseIso i) l ≫
        probePostcompose (V := Chart) (A := A) (SSet.const (coherentNerveEdgeEquiv _ _ e)) := by
    rw [liftEnrichedFamily_restrict _ _ _ _ (lowerSphereUniverseIso i),
      strictHemisphereEnriched_compatible, liftEnrichedFamily, liftEnrichedFamily,
      Functor.map_comp, Category.assoc, Category.assoc, liftEnrichedPostcompose]
  have hl := (strictHemisphereEnriched_restriction p q A i m hm).1
  have hg := (strictHemisphereEnriched_restriction p q A i m hm).2
  rw [show strictEquatorEnriched _ _ _ _ _ _ = _ from hl,
    show strictUpperEnriched _ _ _ _ _ _ = _ from hg,
    ← liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_lower i),
    ← liftEnrichedFamily_restrict _ _ _ _ (upperSphereUniverseIso i)]
  exact ⟨hw, coherentHemisphere_compatible e i _ _ hw, coherentHemisphere_restriction J e i _ _ hw⟩

private theorem lowerPointUniverseIso (i : ℕ) :
    L.map (lowerPoint.{u} i) ≫ (lowerUniverseIso i).hom =
      (uliftStdIso.{u,u+1} ⦋0⦌).hom ≫ lowerPoint.{u+1} i := by
  simp only [lowerPoint, Functor.map_comp, Category.assoc, equatorUniverseIso_lower,
    ← reassoc_of% (equatorUniverseIso_lastVertex i)]

private def strictLastEnriched (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    T ⊗ (Δ[0] : SSet.{u}) ⟶ sliceEnrichedMapping A.val (preBoundaryObj p q).val :=
  strictEnrichedFamily
    (snd (Δ[0] : SSet.{u}) (A.val.left ⊗ T) ≫ m ≫ liftedSphereLastEvaluation p q i ≫
      pointCotensorNatIso.hom.app X)
    (by
      rw [Category.assoc, Category.assoc, Category.assoc]
      change snd (Δ[0] : SSet.{u}) (A.val.left ⊗ T) ≫ m ≫ strictSphereBase p q i = _
      rw [hm])

/-- Reading the lower family at the large equatorial last vertex gives the
lift of evaluation at the literal strict last vertex in the source slice.
This identity is on the entire simplicial probe, with its recorded base. -/
theorem strictLowerEnriched_lastVertex (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    (L.obj T ◁ lowerPoint.{u+1} i) ≫
        liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm) =
      liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌) (strictLastEnriched p q A i m hm) := by
  rw [liftEnrichedFamily_restrict _ _ _ _ (lowerPointUniverseIso i)]
  apply congrArg (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌))
  unfold strictLowerEnriched strictLastEnriched
  rw [strictEnrichedFamily_restrict]
  apply strictEnrichedFamily_congr
  exact strictLowerFamily_last p q i m

end

end HigherToposTheory.RelativeHomotopyBoundary
