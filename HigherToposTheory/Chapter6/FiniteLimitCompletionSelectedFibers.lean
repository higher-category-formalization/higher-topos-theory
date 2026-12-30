module

public import HigherToposTheory.Chapter6.FiniteLimitCompletionCoreImage
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.UndercategoryFibers
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all HigherToposTheory.Chapter6.FiniteLimitCompletionEdgeFibers
import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# Restriction of the original completion fiber

The right endpoint selects the left-exact maps out of the completed apex.
The left endpoint then lands in the stagewise selected mapping space.
-/

public section

open CategoryTheory EnrichedCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private abbrev WE := simplicialGeometricWeakEquivalences.{u}

private instance : WE.{u}.HasTwoOutOfThreeProperty := by
  change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

theorem homotopyInverse_iff_geometricWeakEquivalence {A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    HasSimplicialHomotopyInverse f ↔ simplicialGeometricWeakEquivalences f :=
  (isIso_toKanHomotopyCategory_map_iff_of_kan f).symm.trans
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).symm

/-- Restrict the actual simplicial map between selected subcomplexes. -/
def subcomplexRestriction {A B : SSet.{u}} (f : A ⟶ B)
    (U : A.Subcomplex) (V : B.Subcomplex) (h : U ≤ V.preimage f) : U.toSSet ⟶ V.toSSet :=
  Subcomplex.lift (U.ι ≫ f) (by
    rintro n _ ⟨x, rfl⟩
    exact h n x.property)

@[reassoc (attr := simp)]
theorem subcomplexRestriction_ι {A B : SSet.{u}} (f : A ⟶ B)
    (U : A.Subcomplex) (V : B.Subcomplex) (h : U ≤ V.preimage f) :
    subcomplexRestriction f U V h ≫ V.ι = U.ι ≫ f :=
  Subcomplex.lift_ι _ _

/-- A selection of components of the cylinder space at fixed Cat∞ vertices. -/
abbrev catCylinderSelection (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :=
  componentSubcomplex (catCylinderComponentPredicate C E P hP)

private theorem preimage_catCylinderSelection (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :
    Subcomplex.range (liftFunctorCoreToHom C E P) =
      (catCylinderSelection C E P hP).preimage (catInfinityHomCylinderMap C E) := by
  rw [range_liftFunctorCoreToHom]
  ext n s
  change (∀ i : ⦋0⦌ ⟶ n.unop, P (catInfinity.homVertexEquiv C E ((C ⟶[SSet.{u+1}] E).map i.op s))) ↔
    ∀ i : ⦋0⦌ ⟶ n.unop, catCylinderComponentPredicate C E P hP (π₀.mk
      ((cylinderMappingFiber (catInfinity.vertexEquiv.symm C) (catInfinity.vertexEquiv.symm E)).map i.op
        ((catInfinityHomCylinderMap C E).app n s)))
  simp only [← NatTrans.naturality_apply, catCylinderComponentPredicate_mk, catEdgeFunctor_homCylinderMap]

/-- The core inclusion followed by the original enriched-to-cylinder map,
with the prescribed component selection in the target. -/
def liftFunctorCoreCylinderComparison (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :
    liftedFunctorCore C E P ⟶ (catCylinderSelection C E P hP).toSSet :=
  Subcomplex.toRange (liftFunctorCoreToHom C E P) ≫
    (Subcomplex.eqToIso (preimage_catCylinderSelection C E P hP)).hom ≫
    fiberPreimageMap (catInfinityHomCylinderMap C E) (catCylinderSelection C E P hP)

@[reassoc (attr := simp)]
theorem liftFunctorCoreCylinderComparison_ι (C E : SmallQuasicategory.{u}) (P : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :
    liftFunctorCoreCylinderComparison C E P hP ≫ (catCylinderSelection C E P hP).ι =
      liftFunctorCoreToHom C E P ≫ catInfinityHomCylinderMap C E := by
  simp only [liftFunctorCoreCylinderComparison, Category.assoc, fiberPreimageMap_ι,
    Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc, Subcomplex.toRange_ι_assoc]

private theorem hasSimplicialHomotopyInverse_fiberPreimageMap {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (r : A ⟶ B) (Q : π₀ B → Prop) (hr : HasSimplicialHomotopyInverse r) :
    HasSimplicialHomotopyInverse (fiberPreimageMap r (componentSubcomplex Q)) := by
  let P : π₀ A → Prop := fun c ↦ Q (mapπ₀ r c)
  let h := componentSubcomplex_eq_preimage r P Q (fun _ ↦ Iff.rfl)
  let e := Subcomplex.eqToIso h
  have he : e.hom ≫ fiberPreimageMap r (componentSubcomplex Q) =
      componentSubcomplexMap r P Q (fun _ hx ↦ hx) := by
    apply (cancel_mono (componentSubcomplex Q).ι).1
    rw [Category.assoc, fiberPreimageMap_ι, ← Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
      componentSubcomplexMap_ι]
  let : (componentSubcomplex P).toSSet.KanComplex := componentSubcomplex_kanComplex P
  let : (componentSubcomplex Q).toSSet.KanComplex := componentSubcomplex_kanComplex Q
  let : ((componentSubcomplex Q).preimage r).toSSet.KanComplex := h ▸ componentSubcomplex_kanComplex P
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ e.hom (𝟙 _)
    (by simpa only [Category.comp_id] using he.symm)
    (hasSimplicialHomotopyInverse_componentSubcomplexMap r P Q (fun _ ↦ Iff.rfl) hr)

/-- On the prescribed full core, the actual cylinder comparison is still
a geometric weak equivalence. -/
theorem geometricWeakEquivalence_liftFunctorCoreCylinderComparison (C E : SmallQuasicategory.{u})
    (P : (C.val ⟶ E.val) → Prop) (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g)) :
    simplicialGeometricWeakEquivalences (liftFunctorCoreCylinderComparison C E P hP) := by
  let : (cylinderMappingFiber (catInfinity.vertexEquiv.symm C)
    (catInfinity.vertexEquiv.symm E)).KanComplex := cylinderMappingFiber_kanComplex _ _
  have h := (homotopyInverse_iff_geometricWeakEquivalence _).2
    (geometricWeakEquivalence_catInfinityHomCylinderMap C E)
  have hp := hasSimplicialHomotopyInverse_fiberPreimageMap _ (catCylinderComponentPredicate C E P hP) h
  unfold liftFunctorCoreCylinderComparison
  exact WE.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (WE.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hp))


private theorem exists_selectedMapFromFamily {A B S T : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (r : A ⟶ B) (s : A ⟶ T) (P : π₀ B → Prop) (Q : π₀ T → Prop)
    (g : S ⟶ A) (b : S ⟶ (componentSubcomplex P).toSSet)
    (t : S ⟶ (componentSubcomplex Q).toSSet)
    (hr : HasSimplicialHomotopyInverse r) (hb : WE b) (ht : WE t)
    (hbr : b ≫ (componentSubcomplex P).ι = g ≫ r)
    (hts : t ≫ (componentSubcomplex Q).ι = g ≫ s) :
    ∃ h : (componentSubcomplex P).preimage r ≤ (componentSubcomplex Q).preimage s,
      WE (subcomplexRestriction s ((componentSubcomplex P).preimage r) (componentSubcomplex Q) h) := by
  let A' := (componentSubcomplex P).preimage r
  let Q' := componentSubcomplex Q
  have hg : Subcomplex.range g ≤ A' := by
    rintro n _ ⟨x, rfl⟩
    have h := congrArg (fun k : S ⟶ B ↦ k.app n x) hbr
    change (b.app n x).val = r.app n (g.app n x) at h
    change r.app n (g.app n x) ∈ (componentSubcomplex P).obj n
    exact h ▸ (b.app n x).property
  let g' := Subcomplex.lift g hg
  have hg' : g' ≫ A'.ι = g := Subcomplex.lift_ι _ _
  have hgb : g' ≫ fiberPreimageMap r (componentSubcomplex P) = b := by
    apply (cancel_mono (componentSubcomplex P).ι).1
    rw [Category.assoc, fiberPreimageMap_ι, ← Category.assoc, hg', hbr]
  have hgWe : WE g' := WE.of_postcomp _ _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fiberPreimageMap r P hr)) (hgb ▸ hb)
  have πg : Function.Surjective (mapπ₀ g') :=
    (bijective_mapπ₀_of_localized_isIso WE.Q g' (Localization.inverts WE.Q WE g' hgWe)).2
  have h : A' ≤ Q'.preimage s := by
    have htop : ∃ l : A'.toSSet ⟶ Q'.toSSet, l ≫ Q'.ι = A'.ι ≫ s := by
      apply (factors_componentSubcomplex_iff Q _).2
      intro v
      obtain ⟨c, hc⟩ := πg (π₀.mk v)
      induction c using π₀.rec with
      | mk x =>
        have hπ := congrArg (mapπ₀ (A'.ι ≫ s)) hc
        rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk] at hπ
        rw [← hπ]
        have hw : g' ≫ A'.ι ≫ s = t ≫ Q'.ι := by rw [← Category.assoc, hg', hts]
        have hx := congrArg (fun f : S ⟶ T ↦ f.app (op ⦋0⦌) x) hw
        change (A'.ι ≫ s).app _ (g'.app _ x) = (t.app _ x).val at hx
        rw [hx]
        exact (mem_componentSubcomplex_obj_zero Q _).1 (t.app _ x).property
    obtain ⟨l, hl⟩ := htop
    intro n x hx
    have hv := congrArg (fun f : A'.toSSet ⟶ T ↦ f.app n ⟨x, hx⟩) hl
    change (l.app n ⟨x, hx⟩).val = s.app n x at hv
    change s.app n x ∈ Q'.obj n
    rw [← hv]
    exact (l.app n ⟨x, hx⟩).property
  let k := subcomplexRestriction s A' Q' h
  have hk : g' ≫ k = t := by
    apply (cancel_mono Q'.ι).1
    rw [Category.assoc, subcomplexRestriction_ι, ← Category.assoc, hg', hts]
  exact ⟨h, WE.of_precomp _ _ hgWe (hk ▸ ht)⟩

abbrev completionEdge {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) :=
  ((catInfinity.edgeEquiv C D).symm F).val

abbrev fatCompletionFiber {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val)
    (E : SmallQuasicategory.{u}) :=
  fatUndercategoryFiber (completionEdge F) (SSet.const (catInfinity.vertexEquiv.symm E))

/-- Restrict the fat completion fiber to its source, then read the resulting
actual cylinder. -/
def fatCompletionSource {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    fatCompletionFiber F E ⟶ cylinderMappingFiber (catInfinity.vertexEquiv.symm C)
      (catInfinity.vertexEquiv.symm E) :=
  fatFiberRestrict (completionEdge F) (edgeEndpoint 0) (edgeEndpoint_zero_catInfinityEdge F) _ ≫
    (fatPointFiberIsoCylinder _ _).hom

/-- Restrict the fat completion fiber to its target, then read the resulting
actual cylinder. -/
def fatCompletionTarget {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    fatCompletionFiber F E ⟶ cylinderMappingFiber (catInfinity.vertexEquiv.symm D)
      (catInfinity.vertexEquiv.symm E) :=
  fatFiberRestrict (completionEdge F) (edgeEndpoint 1) (edgeEndpoint_one_catInfinityEdge F) _ ≫
    (fatPointFiberIsoCylinder _ _).hom

set_option maxHeartbeats 700000 in
/-- The specified final-end restriction on the completion edge is a weak
equivalence in the cylinder model. -/
theorem geometricWeakEquivalence_fatCompletionTarget {C D : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    simplicialGeometricWeakEquivalences (fatCompletionTarget F E) := by
  let a := completionEdge F
  let y := catInfinity.vertexEquiv.symm E
  let h := edgeEndpoint_one_catInfinityEdge F
  let f := restrictFiber a (edgeEndpoint 1) h (SSet.const y)
  have hf : trivialKanFibrations f := by
    apply trivialKanFibrations_restrictFiber
    exact isRightAnodyne_const_stdSimplex_last 1
  let k := fatUndercategoryFiberComparison a (SSet.const y)
  have hk : WE k := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison _ _)
  apply WE.of_precomp k _ hk
  unfold fatCompletionTarget
  rw [← Category.assoc, ← restrictFiber_fatComparison, Category.assoc]
  exact WE.comp_mem _ _ (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hf)
    (WE.comp_mem _ _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison _ _)) (MorphismProperty.of_isIso _ _))

set_option maxHeartbeats 700000 in
/-- The core equivalence in the completion theorem is the source-end
restriction on the very same fat families of maps out of the target.
The source restriction compares the original selected mapping spaces. -/
theorem exists_fatCompletionSelectedRestriction {C D E : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) (P : (D.val ⟶ E.val) → Prop) (Q : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g))
    (hQ : ∀ {f g}, AreHomotopic f g → (Q f ↔ Q g))
    (h : ∀ G, P G → Q (F ≫ G)) (he : categoricalEquivalences (restrictFunctors F h)) :
    ∃ hl : (catCylinderSelection D E P hP).preimage (fatCompletionTarget F E) ≤
        (catCylinderSelection C E Q hQ).preimage (fatCompletionSource F E),
      simplicialGeometricWeakEquivalences (subcomplexRestriction (fatCompletionSource F E)
        ((catCylinderSelection D E P hP).preimage (fatCompletionTarget F E))
        (catCylinderSelection C E Q hQ) hl) := by
  let a := completionEdge F
  let y := catInfinity.vertexEquiv.symm E
  let : (fatCompletionFiber F E).KanComplex := kanComplex_fatUndercategoryFiber a (SSet.const y)
  let : (cylinderMappingFiber (catInfinity.vertexEquiv.symm D) y).KanComplex := cylinderMappingFiber_kanComplex _ _
  let g := liftFunctorCoreToHom D E P
  let b := liftFunctorCoreCylinderComparison D E P hP
  let t := liftCompletionRestriction F h ≫ liftFunctorCoreCylinderComparison C E Q hQ
  have ht : WE t := WE.comp_mem _ _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_liftCompletionRestriction F h he))
    (geometricWeakEquivalence_liftFunctorCoreCylinderComparison C E Q hQ)
  obtain ⟨w, hw₀, hw₁⟩ := exists_fatCompletionFiberFamily F g
  have hb : b ≫ (catCylinderSelection D E P hP).ι = w ≫ fatCompletionTarget F E := by
    rw [liftFunctorCoreCylinderComparison_ι]
    exact hw₁.symm
  have ht' : t ≫ (catCylinderSelection C E Q hQ).ι = w ≫ fatCompletionSource F E := by
    rw [Category.assoc, liftFunctorCoreCylinderComparison_ι, ← Category.assoc,
      liftCompletionRestriction_toHom, Category.assoc]
    exact hw₀.symm
  exact exists_selectedMapFromFamily _ _ _ _ w b t ((homotopyInverse_iff_geometricWeakEquivalence _).2
    (geometricWeakEquivalence_fatCompletionTarget F E))
    (geometricWeakEquivalence_liftFunctorCoreCylinderComparison D E P hP) ht hb ht'


variable {X : SSet.{u}}

/-- The original thin point fiber compared with cylinders of arrows. -/
def thinPointFiberCylinder (x y : X _⦋0⦌) :
    simplicialUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y) ⟶
      cylinderMappingFiber x y :=
  fatUndercategoryFiberComparison (SSet.const x) (SSet.const y) ≫ (fatPointFiberIsoCylinder x y).hom

theorem geometricWeakEquivalence_thinPointFiberCylinder [X.Quasicategory] (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (thinPointFiberCylinder x y) :=
  WE.comp_mem _ _ (simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison _ _)) (MorphismProperty.of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
theorem thinPointFiberCylinder_probe (x y : X _⦋0⦌) {T : SSet.{u}}
    (g : T ⟶ simplicialUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const y)) :
    (cylinderMappingFiberHomEquiv x y (g ≫ thinPointFiberCylinder x y)).val =
      cylinderToPrefixJoin T ≫ fiberCone (SSet.const x) (SSet.const y) g := by
  rw [thinPointFiberCylinder, ← Category.assoc, fatPointFiberIsoCylinder_probe,
    fatConeFiberHomEquiv_comparison, ← Category.assoc, pointFatCylinder,
    Category.assoc, ← fatJoinPointIso_hom_comp_pointFatJoinComparison]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, pointFatJoinComparison_onCylinder]

abbrev thinCompletionFiber {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val)
    (E : SmallQuasicategory.{u}) :=
  simplicialUndercategoryFiber (completionEdge F) (SSet.const (catInfinity.vertexEquiv.symm E))

/-- The original completion edge followed by restriction to its source. -/
def thinCompletionSource {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    thinCompletionFiber F E ⟶ cylinderMappingFiber (catInfinity.vertexEquiv.symm C)
      (catInfinity.vertexEquiv.symm E) :=
  restrictFiber (completionEdge F) (edgeEndpoint 0) (edgeEndpoint_zero_catInfinityEdge F) (SSet.const _) ≫
    thinPointFiberCylinder _ _

/-- The original completion edge followed by restriction to its target. -/
def thinCompletionTarget {C D : SmallQuasicategory.{u}} (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    thinCompletionFiber F E ⟶ cylinderMappingFiber (catInfinity.vertexEquiv.symm D)
      (catInfinity.vertexEquiv.symm E) :=
  restrictFiber (completionEdge F) (edgeEndpoint 1) (edgeEndpoint_one_catInfinityEdge F) (SSet.const _) ≫
    thinPointFiberCylinder _ _

private theorem thinCompletionSource_fat {C D : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    thinCompletionSource F E = fatUndercategoryFiberComparison (completionEdge F)
      (SSet.const (catInfinity.vertexEquiv.symm E)) ≫ fatCompletionSource F E := by
  rw [thinCompletionSource, thinPointFiberCylinder, ← Category.assoc, restrictFiber_fatComparison,
    Category.assoc, fatCompletionSource]

private theorem thinCompletionTarget_fat {C D : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) (E : SmallQuasicategory.{u}) :
    thinCompletionTarget F E = fatUndercategoryFiberComparison (completionEdge F)
      (SSet.const (catInfinity.vertexEquiv.symm E)) ≫ fatCompletionTarget F E := by
  rw [thinCompletionTarget, thinPointFiberCylinder, ← Category.assoc, restrictFiber_fatComparison,
    Category.assoc, fatCompletionTarget]

private theorem geometricWeakEquivalence_preimageComp {A B D : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (g : B ⟶ D) (Q : π₀ D → Prop)
    (hf : HasSimplicialHomotopyInverse f) :
    WE (fiberPreimageMap f ((componentSubcomplex Q).preimage g)) := by
  have e := componentSubcomplex_eq_preimage g (fun c ↦ Q (mapπ₀ g c)) Q (fun _ ↦ Iff.rfl)
  rw [← e]
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_fiberPreimageMap f _ hf)

private theorem exists_selectedRestriction_of_comp {A B D S : SSet.{u}}
    [A.KanComplex] [B.KanComplex] (f : A ⟶ B) (r : B ⟶ D) (s : B ⟶ S)
    (P : π₀ D → Prop) (Q : S.Subcomplex) (hf : HasSimplicialHomotopyInverse f)
    (h : (componentSubcomplex P).preimage r ≤ Q.preimage s)
    (hh : WE (subcomplexRestriction s ((componentSubcomplex P).preimage r) Q h)) :
    ∃ h' : (componentSubcomplex P).preimage (f ≫ r) ≤ Q.preimage (f ≫ s),
      WE (subcomplexRestriction (f ≫ s) ((componentSubcomplex P).preimage (f ≫ r)) Q h') := by
  let U := (componentSubcomplex P).preimage r
  have he : (componentSubcomplex P).preimage (f ≫ r) = U.preimage f := Subcomplex.preimage_comp _ _ _
  have hl : (componentSubcomplex P).preimage (f ≫ r) ≤ Q.preimage (f ≫ s) := by
    rw [he, Subcomplex.preimage_comp]
    exact fun n x hx ↦ h n hx
  let e := Subcomplex.eqToIso he
  have hw : subcomplexRestriction (f ≫ s) ((componentSubcomplex P).preimage (f ≫ r)) Q hl =
      e.hom ≫ fiberPreimageMap f U ≫ subcomplexRestriction s U Q h := by
    apply (cancel_mono Q.ι).1
    simp only [Category.assoc, subcomplexRestriction_ι, fiberPreimageMap_ι_assoc]
    dsimp only [e]
    rw [Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc]
  exact ⟨hl, hw ▸ WE.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (WE.comp_mem _ _ (geometricWeakEquivalence_preimageComp f r P hf) hh)⟩

set_option maxHeartbeats 700000 in
/-- On the literal thin completion edge, the source restriction from
target-selected maps is the equivalence given by the completion. -/
theorem exists_thinCompletionSelectedRestriction {C D E : SmallQuasicategory.{u}}
    (F : C.val ⟶ D.val) (P : (D.val ⟶ E.val) → Prop) (Q : (C.val ⟶ E.val) → Prop)
    (hP : ∀ {f g}, AreHomotopic f g → (P f ↔ P g))
    (hQ : ∀ {f g}, AreHomotopic f g → (Q f ↔ Q g))
    (h : ∀ G, P G → Q (F ≫ G)) (he : categoricalEquivalences (restrictFunctors F h)) :
    ∃ hl : (catCylinderSelection D E P hP).preimage (thinCompletionTarget F E) ≤
        (catCylinderSelection C E Q hQ).preimage (thinCompletionSource F E),
      simplicialGeometricWeakEquivalences (subcomplexRestriction (thinCompletionSource F E)
        ((catCylinderSelection D E P hP).preimage (thinCompletionTarget F E))
        (catCylinderSelection C E Q hQ) hl) := by
  let a := completionEdge F
  let y := catInfinity.vertexEquiv.symm E
  let : (thinCompletionFiber F E).KanComplex := kanComplex_simplicialUndercategoryFiber a (SSet.const y)
  let : (fatCompletionFiber F E).KanComplex := kanComplex_fatUndercategoryFiber a (SSet.const y)
  obtain ⟨hFat, hFatWe⟩ := exists_fatCompletionSelectedRestriction F P Q hP hQ h he
  rw [thinCompletionTarget_fat, thinCompletionSource_fat]
  exact exists_selectedRestriction_of_comp _ (fatCompletionTarget F E) (fatCompletionSource F E)
    (catCylinderComponentPredicate D E P hP) _ (hasSimplicialHomotopyInverse_fatUndercategoryFiberComparison _ _)
    hFat hFatWe

end

end HigherToposTheory.FiniteLimitColimit
