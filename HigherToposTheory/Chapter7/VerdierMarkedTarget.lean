module

public import HigherToposTheory.Chapter7.VerdierBasepoint
public import HigherToposTheory.Chapter7.VerdierMarkedIndex
public import HigherToposTheory.Chapter7.VerdierSphereCoordinates
import all HigherToposTheory.Chapter7.VerdierSphereCoordinates
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Limits.Comma

/-!
# Localized pointed targets on the strict marked index

The actual augmentation gives the pointwise comparison of the target
groups. Its restriction along the initial marked functor uses the same
chosen representing path at each strict stage.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace HigherToposTheory.VerdierClasses

open HypercoverFiniteRefinement HypercoverIndex LocalModelStructure SimplicialHomotopyGroup

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {A : ObjectClass J X} {V : Index A} {G : Cᵒᵖ ⥤ SSet.{u}} {n : ℕ}

abbrev BaseMap (X : C) (G : Cᵒᵖ ⥤ SSet.{u}) :=
  simplicialPresheafMappingSpace (representableSSet X) G

abbrev pointRestriction (a : Index A) (p : BaseMap X G _⦋0⦌) :=
  (simplicialPresheafMappingPrecomp G a.obj.hom).app (op ⦋0⦌) p

section Positive

variable (n : ℕ) (p : BaseMap X G _⦋0⦌)

/-- The actual pointed class map induced by the given original augmentation. -/
def pointedAugEquiv (a : Index A) [(BaseMap X G).KanComplex]
    [(simplicialPresheafMappingSpace a.obj.left G).KanComplex]
    (ha : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G a.obj.hom)) :
    SimplicialHomotopyGroup (BaseMap X G) (n + 1) p ≃
      SimplicialHomotopyGroup (simplicialPresheafMappingSpace a.obj.left G) (n + 1)
        (pointRestriction a p) :=
  Equiv.ofBijective (map (simplicialPresheafMappingPrecomp G a.obj.hom) (pointRestriction a p) rfl) <|
    map_bijective_of_hasSimplicialHomotopyInverse
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
        ((categoricalEquivalences_iff_kanComplex_and_isIso _).2
          ⟨inferInstance, (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 ha⟩)) _ rfl

variable [(BaseMap X G).KanComplex]
  (hKan : ∀ a : Index A, (simplicialPresheafMappingSpace a.obj.left G).KanComplex)
  (hAug : ∀ a : Index A, simplicialGeometricWeakEquivalences
    (simplicialPresheafMappingPrecomp G a.obj.hom))

abbrev atOver (a : (OverV V)ᵒᵖ) : Index A := a.unop.left

abbrev stageEquiv (a : Index A) :=
  let := hKan a
  pointedAugEquiv n p a (hAug a)

/-- The pointed target on the full component overcategory, with the actual
pointed homotopy group at each original underlying hypercover. -/
@[expose] def pointedTarget (V : Index A) : (OverV V)ᵒᵖ ⥤ Type u where
  obj a := SimplicialHomotopyGroup (simplicialPresheafMappingSpace (atOver a).obj.left G)
    (n + 1) (pointRestriction (atOver a) p)
  map {a b} _ := ↾((stageEquiv n p hKan hAug (atOver a)).symm.trans
    (stageEquiv n p hKan hAug (atOver b)))
  map_id a := by
    apply ConcreteCategory.hom_ext
    exact (stageEquiv n p hKan hAug (atOver a)).apply_symm_apply
  map_comp {a b c} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change _ = stageEquiv n p hKan hAug (atOver c)
      ((stageEquiv n p hKan hAug (atOver b)).symm (stageEquiv n p hKan hAug (atOver b) _))
    rw [Equiv.symm_apply_apply]
    rfl

/-- The pointed target transitions are the original precomposition whenever
a strict representative of the underlying refinement is supplied. -/
theorem pointedTarget_map_strict {a b : OverV V} (e : a ⟶ b)
    (r : (show Index A from a.left) ⟶ (show Index A from b.left))
    (_hr : e.left = componentMap r) :
    ∃ hp : (simplicialPresheafMappingPrecomp G r.hom.left).app (op ⦋0⦌)
        (pointRestriction (show Index A from b.left) p) =
      pointRestriction (show Index A from a.left) p,
    ∀ x, (pointedTarget n p hKan hAug V).map e.op x =
      map (simplicialPresheafMappingPrecomp G r.hom.left) _ hp x := by
  let I : Index A := a.left
  let B : Index A := b.left
  have heq : simplicialPresheafMappingPrecomp G B.obj.hom ≫
      simplicialPresheafMappingPrecomp G r.hom.left =
        simplicialPresheafMappingPrecomp G I.obj.hom := by
    rw [← simplicialPresheafMappingPrecomp_comp, Over.w r.hom]
  have hp : (simplicialPresheafMappingPrecomp G r.hom.left).app (op ⦋0⦌) (pointRestriction B p) =
      pointRestriction I p :=
    congrArg (fun f : BaseMap X G ⟶ simplicialPresheafMappingSpace I.obj.left G =>
      f.app (op ⦋0⦌) p) heq
  refine ⟨hp, ?_⟩
  intro x
  let y := (stageEquiv n p hKan hAug B).symm x
  change stageEquiv n p hKan hAug I y = map _ (pointRestriction I p) hp x
  have h := map_comp (n := n + 1) (simplicialPresheafMappingPrecomp G B.obj.hom)
    (pointRestriction B p) rfl (simplicialPresheafMappingPrecomp G r.hom.left)
      (pointRestriction I p) hp y
  have h' : map (simplicialPresheafMappingPrecomp G I.obj.hom) (pointRestriction I p) rfl y =
      map (simplicialPresheafMappingPrecomp G r.hom.left) (pointRestriction I p) hp
        (stageEquiv n p hKan hAug B y) := by
    have eqMaps {f g : BaseMap X G ⟶ simplicialPresheafMappingSpace I.obj.left G}
        (he : f = g) (hf : f.app (op ⦋0⦌) p = pointRestriction I p)
        (hg : g.app (op ⦋0⦌) p = pointRestriction I p) :
        map f (pointRestriction I p) hf y = map g (pointRestriction I p) hg y := by
      subst g
      rfl
    exact (eqMaps heq _ rfl).symm.trans h
  exact h'.trans (congrArg (map _ (pointRestriction I p) hp)
    ((stageEquiv n p hKan hAug B).apply_symm_apply x))

/-- The isomorphism of the full overcategory diagram with the constant diagram
on the actual pointed group of the localized replacement at the base. -/
def pointedTargetIso (V : Index A) :
    pointedTarget n p hKan hAug V ≅
      (CategoryTheory.Functor.const (OverV V)ᵒᵖ).obj
        (SimplicialHomotopyGroup (BaseMap X G) (n + 1) p) :=
  NatIso.ofComponents (fun a => (stageEquiv n p hKan hAug (atOver a)).symm.toIso) (by
    intro a b r
    apply ConcreteCategory.hom_ext
    intro x
    exact (stageEquiv n p hKan hAug (atOver b)).symm_apply_apply _)

/-- DHI 8.6(c)'s first isomorphism, on the full ordinary component overcategory. -/
@[expose] def pointedTargetColimit (V : Index A) :
    ColimitCocone (pointedTarget n p hKan hAug V) := by
  let : IsConnected (OverV V)ᵒᵖ := isConnected_of_hasInitial _
  let S := SimplicialHomotopyGroup (BaseMap X G) (n + 1) p
  let c := constCocone (OverV V)ᵒᵖ S
  exact ⟨(Cocone.precompose (pointedTargetIso n p hKan hAug V).hom).obj c,
    (IsColimit.precomposeHomEquiv _ c).symm (isColimitConstCocone _ _)⟩


end Positive

section Paths

abbrev atMark (a : Marked V) := simplicialPresheafMappingSpace a.obj.left.obj.left G

/-- The path at a strict mark is the original chosen path at V restricted along that mark. -/
abbrev markedPointPath (a : Marked V) (d : ((ihom (Δ[1] : SSet.{u})).obj
    (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).obj (atMark (G := G) a)) _⦋0⦌ :=
  ((ihom (Δ[1] : SSet.{u})).map (simplicialPresheafMappingPrecomp G (mark a).hom.left)).app (op ⦋0⦌) d

private theorem markedPointPath_natural {a b : Marked V} (f : a ⟶ b)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌) :
    ((ihom (Δ[1] : SSet.{u})).map
      (simplicialPresheafMappingPrecomp G f.hom.left.hom.left)).app (op ⦋0⦌)
        (markedPointPath b d) = markedPointPath a d := by
  have e := congrArg (fun k => k.hom.left) (Over.w f.hom)
  change f.hom.left.hom.left ≫ (mark b).hom.left = (mark a).hom.left at e
  have h : simplicialPresheafMappingPrecomp G (mark b).hom.left ≫
      simplicialPresheafMappingPrecomp G f.hom.left.hom.left =
        simplicialPresheafMappingPrecomp G (mark a).hom.left := by
    rw [← simplicialPresheafMappingPrecomp_comp, e]
  change ((ihom (Δ[1] : SSet.{u})).map (simplicialPresheafMappingPrecomp G (mark b).hom.left) ≫
    (ihom (Δ[1] : SSet.{u})).map (simplicialPresheafMappingPrecomp G f.hom.left.hom.left)).app
    (op ⦋0⦌) d = _
  rw [← Functor.map_comp, h]

/-- Each endpoint of the restricted path is the actual pullback of the
corresponding endpoint at V. -/
theorem markedPointPath_end (a : Marked V)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (i : Fin 2) :
    pathEnd (markedPointPath a d) i =
      (simplicialPresheafMappingPrecomp G (mark a).hom.left).app (op ⦋0⦌) (pathEnd d i) :=
  (pathEnd_natural _ _ _).symm

/-- A path starting at the literal replacement of the chosen point on V
starts at its literal replacement at each marked stage. -/
theorem markedPointPath_initial (a : Marked V) (v : V.obj.left ⟶ G)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (h : pathEnd d 0 = simplicialPresheafMappingVertexEquiv V.obj.left G v) :
    pathEnd (markedPointPath a d) 0 =
      simplicialPresheafMappingVertexEquiv _ G ((mark a).hom.left ≫ v) := by
  rw [markedPointPath_end, h]
  apply NatTrans.ext
  funext T
  ext m x
  rfl

/-- If the path at V ends at the restriction of the original global vertex,
its restriction to any marked stage ends at the same global vertex there. -/
theorem markedPointPath_global (a : Marked V) (p : BaseMap X G _⦋0⦌)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (h : pathEnd d 1 = pointRestriction V p) :
    pathEnd (markedPointPath a d) 1 = pointRestriction a.obj.left p := by
  rw [markedPointPath_end, h]
  have e : simplicialPresheafMappingPrecomp G V.obj.hom ≫
      simplicialPresheafMappingPrecomp G (mark a).hom.left =
        simplicialPresheafMappingPrecomp G a.obj.left.obj.hom := by
    rw [← simplicialPresheafMappingPrecomp_comp, Over.w (mark a).hom]
  exact congrArg (fun f => f.app (op ⦋0⦌) p) e

/-- Transport along the chosen path commutes with the original strict
refinement maps, because those maps preserve the entire restricted path. -/
theorem markedPointPath_transport {a b : Marked V}
    [(atMark (G := G) a).KanComplex] [(atMark (G := G) b).KanComplex] (f : a ⟶ b)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (n : ℕ) :
    ∃ h : ∀ i, (simplicialPresheafMappingPrecomp G f.hom.left.hom.left).app (op ⦋0⦌)
        (pathEnd (markedPointPath b d) i) = pathEnd (markedPointPath a d) i,
      ∀ x, pointPathTransport n (markedPointPath a d)
          (map (simplicialPresheafMappingPrecomp G f.hom.left.hom.left) _ (h 0) x) =
        map (simplicialPresheafMappingPrecomp G f.hom.left.hom.left) _ (h 1)
          (pointPathTransport n (markedPointPath b d) x) := by
  let f' := simplicialPresheafMappingPrecomp G f.hom.left.hom.left
  have e : ((ihom (Δ[1] : SSet.{u})).map f').app (op ⦋0⦌)
      (markedPointPath b d) = markedPointPath a d := markedPointPath_natural f d
  refine ⟨fun i => (pathEnd_natural f' _ i).trans (congrArg (fun d => pathEnd d i) e), ?_⟩
  intro x
  have aux (w : ((ihom (Δ[1] : SSet.{u})).obj (atMark (G := G) a)) _⦋0⦌)
      (hw : ((ihom (Δ[1] : SSet.{u})).map f').app (op ⦋0⦌) (markedPointPath b d) = w) :
      pointPathTransport n w
          (map f' _ ((pathEnd_natural f' _ 0).trans (congrArg (fun d => pathEnd d 0) hw)) x) =
        map f' _ ((pathEnd_natural f' _ 1).trans (congrArg (fun d => pathEnd d 1) hw))
          (pointPathTransport n (markedPointPath b d) x) := by
    subst w
    exact pointPathTransport_natural n f' (markedPointPath b d) x
  exact aux _ e

private theorem map_eq_of_arrow_eq {Y Z : SSet.{u}} {z : Y _⦋0⦌} {w : Z _⦋0⦌}
    {f g : Y ⟶ Z} (e : f = g) (hf : f.app (op ⦋0⦌) z = w)
    (hg : g.app (op ⦋0⦌) z = w) (x : SimplicialHomotopyGroup Y n z) :
    map f w hf x = map g w hg x := by
  subst g
  rfl

private theorem map_cast_points {Y Z : SSet.{u}} (f : Y ⟶ Z)
    {y y' : Y _⦋0⦌} {z z' : Z _⦋0⦌} (ey : y = y') (ez : z = z')
    (h : f.app (op ⦋0⦌) y = z) (h' : f.app (op ⦋0⦌) y' = z')
    (x : SimplicialHomotopyGroup Y n y) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup Z n) ez) (map f z h x) =
      map f z' h' (Equiv.cast (congrArg (SimplicialHomotopyGroup Y n) ey) x) := by
  cases ey
  cases ez
  rfl

abbrev restrictMap {a b : Marked V} (f : a ⟶ b) :
    atMark (G := G) b ⟶ atMark (G := G) a :=
  simplicialPresheafMappingPrecomp G f.hom.left.hom.left

private theorem markedEnd_natural {a b : Marked V} (f : a ⟶ b)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌) (i : Fin 2) :
    (restrictMap f).app (op ⦋0⦌) (pathEnd (markedPointPath b d) i) =
      pathEnd (markedPointPath a d) i :=
  (pathEnd_natural (restrictMap f) _ i).trans
    (congrArg (fun e => pathEnd e i) (markedPointPath_natural f d))

/-- The homotopy groups at the restrictions of the chosen path's initial vertex.
The transitions are induced by the original strict arrows. -/
def markedPathStart (V : Index A) (n : ℕ)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌) :
    (Marked V)ᵒᵖ ⥤ Type u where
  obj a := SimplicialHomotopyGroup (atMark a.unop) (n + 1) (pathEnd (markedPointPath a.unop d) 0)
  map f := ↾map (restrictMap f.unop) _ (markedEnd_natural f.unop d 0)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    have e : restrictMap (G := G) (𝟙 a.unop) = 𝟙 _ :=
      simplicialPresheafMappingPrecomp_id _ _
    exact (map_eq_of_arrow_eq e _ rfl x).trans (map_id x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    have e : restrictMap (G := G) (f ≫ g).unop = restrictMap f.unop ≫ restrictMap g.unop :=
      simplicialPresheafMappingPrecomp_comp _ _ _
    exact (map_eq_of_arrow_eq e _ _ x).trans
      (map_comp (restrictMap f.unop) _ (markedEnd_natural f.unop d 0)
        (restrictMap g.unop) _ (markedEnd_natural g.unop d 0) x)

/-- The chosen path supplies a natural isomorphism from the actual pointed
groups at its initial vertex to the localized pointed target on the marked index. -/
def markedPathTargetIso (V : Index A) (n : ℕ) (p : BaseMap X G _⦋0⦌)
    [(BaseMap X G).KanComplex]
    (hKan : ∀ a : Index A, (simplicialPresheafMappingSpace a.obj.left G).KanComplex)
    (hAug : ∀ a : Index A, simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp G a.obj.hom))
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (h : pathEnd d 1 = pointRestriction V p) :
    markedPathStart V n d ≅ (markedToComponents V).op ⋙ pointedTarget n p hKan hAug V := by
  let eqAt (a : Marked V) := markedPointPath_global a p d h
  let changePt (a : Marked V) := Equiv.cast
    (congrArg (SimplicialHomotopyGroup (atMark a) (n + 1)) (eqAt a))
  let transport (a : Marked V) :=
    let := hKan a.obj.left
    (pointPathTransport n (markedPointPath a d)).trans (changePt a)
  refine NatIso.ofComponents (fun a => (transport a.unop).toIso) ?_
  intro a b f
  apply ConcreteCategory.hom_ext
  intro x
  let aa := a.unop
  let bb := b.unop
  let r := f.unop
  let := hKan aa.obj.left
  let := hKan bb.obj.left
  obtain ⟨he, hn⟩ := markedPointPath_transport r d n
  obtain ⟨hr, hmap⟩ := pointedTarget_map_strict n p hKan hAug
    ((markedToComponents V).map r) r.hom.left rfl
  change changePt bb (pointPathTransport n (markedPointPath bb d)
      (map (restrictMap r) _ (he 0) x)) =
    (pointedTarget n p hKan hAug V).map ((markedToComponents V).map r).op
      (changePt aa (pointPathTransport n (markedPointPath aa d) x))
  rw [hn x, hmap]
  exact map_cast_points (restrictMap r) (eqAt aa) (eqAt bb) (he 1) hr _

private theorem transposeAt_precomp {P Q : Cᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (r : P ⟶ Q) (f : presheafTensor Q K ⟶ G) :
    transposeAt P K (presheafTensorMapLeft r K ≫ f) =
      transposeAt Q K f ≫ simplicialPresheafMappingPrecomp G r := by
  apply (transposeAt P K).symm.injective
  simp only [transposeAt, Equiv.symm_symm, Equiv.apply_symm_apply,
    simplicialPresheafMappingHomEquiv_precomp]

private theorem cast_mk {Y : SSet.{u}} {p q : Y _⦋0⦌} (e : p = q) (f : Y.PtSimplex n p) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup Y n) e) (SimplicialHomotopyGroup.mk f) =
      SimplicialHomotopyGroup.mk (e ▸ f) := by
  cases e
  rfl

private theorem cast_simplex_map {Y : SSet.{u}} {p q : Y _⦋0⦌} (e : p = q)
    (f : Y.PtSimplex n p) : (show Y.PtSimplex n q from e ▸ f).map = f.map := by
  cases e
  rfl

/-- The literal replacement spheres are naturally the groups at the initial
vertices of the actual restricted path, on strict acyclic marks. -/
def markedSphereStartIso (V : Index A) (n : ℕ) (w : V.obj.left ⟶ G)
    (hKan : ∀ a : Index A, (simplicialPresheafMappingSpace a.obj.left G).KanComplex)
    (d : ((ihom (Δ[1] : SSet.{u})).obj (simplicialPresheafMappingSpace V.obj.left G)) _⦋0⦌)
    (h : pathEnd d 0 = simplicialPresheafMappingVertexEquiv V.obj.left G w) :
    markedSource V (n + 1) w ≅ markedPathStart V n d := by
  let pt (a : Marked V) := (markedPointPath_initial a w d h).symm
  let coord (a : Marked V) :=
    let := hKan a.obj.left
    (sphereClassesEquivHomotopyGroup (n := n + 1) (mark a).hom.left w).trans
      (Equiv.cast (congrArg (SimplicialHomotopyGroup _ (n + 1)) (pt a)))
  refine NatIso.ofComponents (fun a => (coord a.unop).toIso) ?_
  intro a b f
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨x, rfl⟩ := Quot.mk_surjective x
  change coord b.unop ((markedSource V (n + 1) w).map f.unop.op (Quot.mk _ x)) =
    SimplicialHomotopyGroup.map (simplicialPresheafMappingPrecomp G f.unop.hom.left.hom.left)
      _ _ (coord a.unop (Quot.mk _ x))
  rw [markedSource_map_mk]
  change Equiv.cast (congrArg (SimplicialHomotopyGroup _ (n + 1)) (pt b.unop))
      (SimplicialHomotopyGroup.mk (sphereRepresentative _ _ _)) =
    SimplicialHomotopyGroup.map _ _ _
      (Equiv.cast (congrArg (SimplicialHomotopyGroup _ (n + 1)) (pt a.unop))
        (SimplicialHomotopyGroup.mk (sphereRepresentative _ _ x)))
  rw [cast_mk (pt b.unop), cast_mk (pt a.unop), map_mk]
  apply congrArg SimplicialHomotopyGroup.mk
  apply RelativeMorphism.ext
  simp only [cast_simplex_map, PtSimplex.pushforward'_map, sphereRepresentative_map,
    markedPullback_val, transposeAt_precomp, Category.assoc]



end Paths

section Zero

variable {V : Index A} (w : V.obj.left ⟶ G)
  (hKan : ∀ a : Index A, (simplicialPresheafMappingSpace a.obj.left G).KanComplex)
  (hAug : ∀ a : Index A, simplicialGeometricWeakEquivalences
    (simplicialPresheafMappingPrecomp G a.obj.hom))

/-- The component map induced by the given original augmentation. -/
def zeroAugEquiv (a : Index A) : π₀ (BaseMap X G) ≃
    π₀ (simplicialPresheafMappingSpace a.obj.left G) :=
  Equiv.ofBijective (mapπ₀ (simplicialPresheafMappingPrecomp G a.obj.hom))
    ((isIso_iff_bijective (π₀Functor.map _)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ (hAug a)))

/-- Read the free vertex and invert the original augmentation on components. -/
def markedZeroAugEquiv (a : Marked V) :
    SphereClasses 0 (mark a).hom.left w ≃ π₀ (BaseMap X G) :=
  let := hKan a.obj.left
  (sphereZeroClassesEquiv (mark a).hom.left w).trans (zeroAugEquiv hAug a.obj.left).symm

/-- The original zero-sphere coordinates agree with the constant component
target. The stage readback is along the actual augmentation. -/
def markedZeroTargetIso (V : Index A) (w : V.obj.left ⟶ G) :
    markedSource V 0 w ≅
      (markedToComponents V).op ⋙ ((CategoryTheory.Functor.const (OverV V)ᵒᵖ).obj
        (π₀ (BaseMap X G))) := by
  refine NatIso.ofComponents (fun a => (markedZeroAugEquiv w hKan hAug a.unop).toIso) ?_
  intro a b f
  apply ConcreteCategory.hom_ext
  intro c
  obtain ⟨x, rfl⟩ := Quot.mk_surjective c
  let P := a.unop.obj.left.obj.left
  let Q := b.unop.obj.left.obj.left
  let r := f.unop.hom.left.hom.left
  let eP := zeroAugEquiv hAug a.unop.obj.left
  let eQ := zeroAugEquiv hAug b.unop.obj.left
  let := hKan a.unop.obj.left
  let := hKan b.unop.obj.left
  change eQ.symm (sphereZeroClassesEquiv (mark b.unop).hom.left w
      ((markedSource V 0 w).map f.unop.op (Quot.mk _ x))) =
    eP.symm (sphereZeroClassesEquiv (mark a.unop).hom.left w (Quot.mk _ x))
  rw [markedSource_map_mk]
  apply eQ.injective
  rw [Equiv.apply_symm_apply]
  have hcomp : simplicialPresheafMappingPrecomp G a.unop.obj.left.obj.hom ≫
      simplicialPresheafMappingPrecomp G r =
      simplicialPresheafMappingPrecomp G b.unop.obj.left.obj.hom := by
    rw [← simplicialPresheafMappingPrecomp_comp, Over.w f.unop.hom.left.hom]
  have he (p : π₀ (BaseMap X G)) : eQ p =
      mapπ₀ (simplicialPresheafMappingPrecomp G r) (eP p) := by
    obtain ⟨p, rfl⟩ := π₀.mk_surjective p
    change mapπ₀ _ (π₀.mk p) = mapπ₀ _ (mapπ₀ _ (π₀.mk p))
    simp only [mapπ₀_mk]
    exact congrArg (fun k : BaseMap X G ⟶ simplicialPresheafMappingSpace Q G =>
      π₀.mk (k.app (op ⦋0⦌) p)) hcomp.symm
  rw [he, Equiv.apply_symm_apply, sphereZeroClassesEquiv_mk, sphereZeroClassesEquiv_mk,
    mapπ₀_mk, markedPullback_val, transposeAt_precomp, ← Category.assoc, SSet.yonedaEquiv_comp]

end Zero

end

end HigherToposTheory.VerdierClasses
