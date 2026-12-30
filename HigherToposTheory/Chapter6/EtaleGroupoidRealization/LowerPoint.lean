module
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DownLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointedLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedSides
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness

/-! HTT 6.3.5.13 (b″), pp. 625–626. Terminal shift as in Keima Akasaka's
Hub #4060 comment 8021263839. After reversal the down leg reads row 0
then column 1 of the original lifted square. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms DisjointCoproductPullback
noncomputable section

section
variable {C D : Type*} [Category* C] [Category* D]
  {a b c x y z : C} {f : a ⟶ b} {g : x ⟶ y}

/-- The given arrow in the indicated endpoint coordinates. -/
private def InEndpoints (f : a ⟶ b) (g : x ⟶ y) : Prop :=
  ∃ (hs : a = x) (ht : y = b), f = eqToHom hs ≫ g ≫ eqToHom ht

private theorem InEndpoints.eq (h : InEndpoints f g) (hs : a = x) (ht : y = b) :
    f = eqToHom hs ≫ g ≫ eqToHom ht :=
  h.choose_spec.choose_spec

private theorem InEndpoints.map (h : InEndpoints f g) (F : C ⥤ D) :
    InEndpoints (F.map f) (F.map g) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, by simp⟩

private theorem InEndpoints.trans {l m : C} {k : l ⟶ m}
    (h : InEndpoints f g) (h' : InEndpoints g k) : InEndpoints f k := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := h'
  exact ⟨rfl, rfl, by simp⟩

private theorem InEndpoints.comp {i : b ⟶ c} {j : y ⟶ z}
    (h : InEndpoints f g) (h' : InEndpoints i j) : InEndpoints (f ≫ i) (g ≫ j) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨_, rfl, rfl⟩ := h'
  exact ⟨rfl, rfl, by simp⟩

private theorem InEndpoints.post (h : InEndpoints f g) {l : a ⟶ c}
    {ht : b = c} (hl : l = f ≫ eqToHom ht) : InEndpoints l g := by
  subst c l
  simpa only [eqToHom_refl, Category.comp_id] using h

private theorem inEndpoints_map_eq {F G : C ⥤ D} (h : F = G) (f : a ⟶ b) :
    InEndpoints (F.map f) (G.map f) := by
  subst G
  exact ⟨rfl, rfl, by simp⟩
end

private theorem inEndpoints_ofEq {K : SSet.{v}} {a b c : K _⦋0⦌}
    (f : Edge a b) (h : a = c) : InEndpoints (homMk f) (homMk (f.ofEq h rfl)) := by
  subst c
  exact ⟨rfl, rfl, by rw [edge_ofEq_rfl]; simp⟩

private abbrev labelMap {x y : ambientOppositeQuasicategories.{v}} (h : x = y) :=
  mapHomotopyCategory (eqToHom (congrArg rightDiagram.{v}.value h))

private theorem lower_action {E E' : Δ[1] ⟶ ambientOppositeCatInfinity.{v}}
    {x y x' y' : ambientOppositeQuasicategories.{v}} (he : E = E')
    (hx : op (ambientOppositeEdgeSource E) = x)
    (hy : op (ambientOppositeEdgeTarget E) = y)
    (hx' : op (ambientOppositeEdgeSource E') = x')
    (hy' : op (ambientOppositeEdgeTarget E') = y')
    (h : x = x') (k : y = y') :
    labelMap k ⋙ mapHomotopyCategory (rightFunctor E' hx' hy') =
      mapHomotopyCategory (rightFunctor E hx hy) ⋙ labelMap h := by
  subst E' x' y'
  unfold labelMap
  rw [eqToHom_refl, eqToHom_refl]
  have hid (K : SSet.{v + 1}) : mapHomotopyCategory (𝟙 K) = 𝟭 (HomotopyCategory K) :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id K)
  rw [hid, hid, Functor.id_comp, Functor.comp_id]

section
variable {Z : SSet.{v + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{v})
    (m : Over.mk p ⟶ ambientUniversalProjection.{v})

/-- One cylinder component, with both casts in the fiber over its source. -/
private def MixedComponent (f : Δ[1] ⟶ Z) {w : ambientOppositeQuasicategories.{v}}
    {a b : HomotopyCategory (rightDiagram.value w)} (α : a ⟶ b) : Prop :=
  ∃ h : straighteningEdgeLabel p ambientLabel f = w,
    InEndpoints α (homMk (mixedEdge p m f h))

variable {p m}
private theorem MixedComponent.read {f : Δ[1] ⟶ Z}
    {w w' : ambientOppositeQuasicategories.{v}}
    {a b : HomotopyCategory (rightDiagram.value w)} {α : a ⟶ b}
    (h : MixedComponent p m f α)
    (hf : straighteningEdgeLabel p ambientLabel f = w') (hw : w' = w) :
    InEndpoints α ((labelMap hw).map (homMk (mixedEdge p m f hf))) := by
  subst w
  obtain ⟨_, hα⟩ := h
  unfold labelMap
  rw [eqToHom_refl, mapHomotopyCategory_map_homMk, edge_map_id]
  exact hα

/-- Identify the initial point before requesting the two faces with a common source. -/
private theorem MixedComponent.source {f d : Δ[1] ⟶ Z}
    {w : ambientOppositeQuasicategories.{v}}
    {a b : HomotopyCategory (rightDiagram.value w)} {α : a ⟶ b}
    (h : MixedComponent p m f α)
    (hfd : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ d)
    (hv : straighteningEdgeLabel p ambientLabel d = w) :
    a = (labelMap hv).obj (.mk (mixedEdgeSrc p m d rfl)) := by
  subst w
  obtain ⟨hf, hs, _, _⟩ := h
  refine hs.trans ?_
  change HomotopyCategory.mk (mixedEdgeSrc p m f hf) = _
  exact congrArg HomotopyCategory.mk (transposedVertex_cast_of_eq p m hfd hf)

/-- Paste the two actual short edges in the diagonal fiber. The middle
endpoint is transported by the same row action on both components. -/
private theorem lower_mixed_paste {f g : Δ[1] ⟶ Z}
    {v₀ w w' : ambientOppositeQuasicategories.{v}}
    {E : Δ[1] ⟶ ambientOppositeCatInfinity.{v}}
    (he : f ≫ p = E)
    (hx' : op (ambientOppositeEdgeSource E) = w)
    (hy' : op (ambientOppositeEdgeTarget E) = w')
    {a : HomotopyCategory (rightDiagram.value w)}
    {b c : HomotopyCategory (rightDiagram.value w')}
    {α : a ⟶ (mapHomotopyCategory (rightFunctor E hx' hy')).obj b} {β : b ⟶ c}
    (hα : MixedComponent p m f α) (hβ : MixedComponent p m g β)
    (hv : v₀ = w) (hf : straighteningEdgeLabel p ambientLabel f = v₀)
    (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = straighteningEdgeLabel p ambientLabel g)
    {s : (rightDiagram.value v₀) _⦋0⦌} (hs : mixedEdgeSrc p m f hf = s)
    (ha : (rightFunctor (f ≫ p) hx hy).app (op ⦋0⦌) (mixedEdgeSrc p m g rfl) =
      mixedEdgeTgt p m f hf) :
    InEndpoints (α ≫ (mapHomotopyCategory (rightFunctor E hx' hy')).map β)
      ((labelMap hv).map (homMk ((mixedEdge p m f hf).ofEq hs rfl) ≫
        homMk (((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy)).ofEq ha rfl))) := by
  have hg := hβ.choose
  have h₁ := (hα.read hf hv).trans ((inEndpoints_ofEq (mixedEdge p m f hf) hs).map (labelMap hv))
  have h₂ := ((hβ.read rfl hg).map (mapHomotopyCategory (rightFunctor E hx' hy'))).trans
    (inEndpoints_map_eq (lower_action he hx hy hx' hy' hv hg) (homMk (mixedEdge p m g rfl)))
  rw [Functor.comp_map, mapHomotopyCategory_map_homMk] at h₂
  rw [Functor.map_comp]
  exact h₁.comp (h₂.trans ((inEndpoints_ofEq
    ((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy)) ha).map (labelMap hv)))
end

section
variable {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
  {e : Δ[1] ⟶ Base.{u + 2}} {U V W N Z : SSet.{u + 2}}
  {I : HomotopyCategory U ⥤ HomotopyCategory W}
  {G : HomotopyCategory U ⥤ HomotopyCategory V}
  {J : HomotopyCategory V ⥤ HomotopyCategory N}
  {K : HomotopyCategory W ⥤ HomotopyCategory N}
  (d : LiftedShiftCornerComparisons X e I G J K) (y : HomotopyCategory U)
  {p : Z ⟶ ambientOppositeCatInfinity.{u + 1}}
  {m : Over.mk p ⟶ ambientUniversalProjection.{u + 1}}

/-- The descended lower side, still in the endpoint coordinates of the
pointed triangle. Only the individual CK and CI components are inputs. -/
private theorem LiftedShiftCornerComparisons.lower_mixed_side
    {f g : Δ[1] ⟶ Z} (he : f ≫ p = row e 0 ≫ inverseImages X)
    (hck : MixedComponent p m f (w := shiftCornerLabel X e 1 1) (d.ck.hom.app (I.obj y)))
    (hci : MixedComponent p m g (w := shiftCornerLabel X e 0 1) (d.ci.hom.app y))
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv : v₀ = shiftCornerLabel X e 1 1)
    (hf : straighteningEdgeLabel p ambientLabel f = v₀)
    (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = straighteningEdgeLabel p ambientLabel g)
    {s : (rightDiagram.value v₀) _⦋0⦌} (hs : mixedEdgeSrc p m f hf = s)
    (ha : (rightFunctor (f ≫ p) hx hy).app (op ⦋0⦌) (mixedEdgeSrc p m g rfl) =
      mixedEdgeTgt p m f hf) :
    let k := mapHomotopyCategory (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1))
    InEndpoints (d.downCK.hom.app (I.obj y) ≫ k.map (d.downCI.hom.app y))
      ((joinedValueDownFunctor (C₂ := shiftCornerQuasicategory X e 1 1) hv).map (homMk ((mixedEdge p m f hf).ofEq hs rfl) ≫
        homMk (((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy)).ofEq ha rfl))) := by
  have h := (lower_mixed_paste he d.hx_ck d.hy_ck hck hci hv hf hx hy hs ha).map
    (rightValueDownFunctor (shiftCornerQuasicategory X e 1 1))
  exact h.post (d.lower_side_eq y)
end

private theorem lower_read_down {v : ambientOppositeQuasicategories.{u + 1}}
    {C : SmallQuasicategory.{u + 1}} (h : v = op C)
    (x : (rightDiagram.value v) _⦋0⦌) :
    (rightValueDownFunctor C).obj ((labelMap h).obj (.mk x)) =
      HomotopyCategory.mk (ULift.down ((eqToHom
        (congrArg ambientPresheaf.{u + 1}.value h)).app (op ⦋0⦌) x)) := rfl

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] edgeInverseImage legIso catInfinity.vertexEquiv
  lTopSqVertex lTopSqHoriz lTopSqVert lTopSqDiag lTopSqDownComp lTopSqAcrossComp reverseShift
  coherentStraighteningAdjunction coherentUnstraighteningHomEquiv straighteningLabel
  straighteningJoinedEdge straighteningJoinedVertex straighteningEdgeMorphism
  straighteningJoinedSimplex
attribute [local irreducible] homotopyCategoryULiftDown SimplicialPresheaf.translateSimplex
  ambientOppositeEdgeFunctor FaceCoordinates DiagonalEquation
section
attribute [local irreducible] PointedSingleFaceCoordinates InEndpoints
  SSet.hoFunctor coherentNerveVertexEquiv rTopEt rTopToLTopOp

private def PointedSide
    {Z : SSet.{u + 2}} (p : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk p ⟶ ambientUniversalProjection.{u + 1})
    (t : Δ[2] ⟶ Z) (d₀ : Δ[1] ⟶ Z) {C : SmallQuasicategory.{u + 1}}
    {v₀ : ambientOppositeQuasicategories.{u + 1}} (hd : straighteningEdgeLabel p ambientLabel d₀ = v₀)
    (hv : v₀ = op C)
    {D B : HomotopyCategory C.1} (side : D ⟶ B) : Prop :=
  let f := stdSimplex.δ (2 : Fin 3) ≫ t
  let b := stdSimplex.δ (0 : Fin 3) ≫ t
  ∀ (hf : straighteningEdgeLabel p ambientLabel f = v₀)
    (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = straighteningEdgeLabel p ambientLabel b)
    (h₀ : mixedEdgeSrc p m f hf = mixedEdgeSrc p m d₀ hd)
    (h₁ : (rightFunctor (f ≫ p) hx hy).app (op ⦋0⦌) (mixedEdgeSrc p m b rfl) =
      mixedEdgeTgt p m f hf),
    InEndpoints side ((joinedValueDownFunctor hv).map
      (homMk ((mixedEdge p m f hf).ofEq h₀ rfl) ≫
        homMk (((mixedEdge p m b rfl).map (rightFunctor (f ≫ p) hx hy)).ofEq h₁ rfl)))

private theorem PointedSingleFaceCoordinates.of_side
    {Z : SSet.{u + 2}} {p : Z ⟶ ambientOppositeCatInfinity.{u + 1}}
    {m : Over.mk p ⟶ ambientUniversalProjection.{u + 1}}
    {t : (Δ[2] : SSet.{u + 2}) ⟶ Z} {d₀ : Δ[1] ⟶ Z}
    {x y z : Tops.{u} _⦋0⦌}
    {i : Edge x y} {k : Edge y z} {l : Edge x z}
    {lo : Edge.CompStruct i k l}
    {v : ambientOppositeQuasicategories.{u + 1}}
    {v₀ : ambientOppositeQuasicategories.{u + 1}} {hd : straighteningEdgeLabel p ambientLabel d₀ = v₀}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hn : v = op (catInfinity.vertexEquiv x.1)}
    {pt : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    {D : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    {hs : D = (joinedValueDownFunctor hv).obj (.mk (mixedEdgeSrc p m d₀ hd))}
    {ht : (joinedValueDownFunctor hv).obj (.mk (mixedEdgeTgt p m d₀ hd)) =
      (mapHomotopyCategory (edgeInverseImage l)).obj (.mk (ULift.down
        ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hn)).app (op ⦋0⦌) pt)))}
    {side : D ⟶ (mapHomotopyCategory (edgeInverseImage i) ⋙
      mapHomotopyCategory (edgeInverseImage k)).obj (.mk (ULift.down
        ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hn)).app (op ⦋0⦌) pt)))}
    (down : PointedSingleFaceCoordinates p m t d₀ hd lo hv hn pt hs ht side)
    (sides : PointedSide p m t d₀ hd hv side) :
    FaceCoordinates (joinedValueDownFunctor hv) (mixedEdge p m d₀ hd) hs ht side
      ((legIso lo).inv.app (.mk (ULift.down
        ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hn)).app (op ⦋0⦌) pt)))) := by
  unfold PointedSingleFaceCoordinates at down
  exact down.elim fun hf h ↦ h.elim fun hx h ↦ h.elim fun hy h ↦
    h.elim fun h₀ h ↦ h.elim fun h₁ h ↦ h.elim fun hb close ↦
      close ((sides hf hx hy h₀ h₁).eq hs hb)

attribute [local irreducible] PointedSide

/-- The down face and its equality as used in `transportSquare_of_cornerFaces`.
The companion retains the same target identification, transported along
the read point equality. -/
private def LowerPair
    {Z : SSet.{u + 2}} {p : Z ⟶ ambientOppositeCatInfinity.{u + 1}}
    {m : Over.mk p ⟶ ambientUniversalProjection.{u + 1}}
    (t' : (Δ[2] : SSet.{u + 2}) ⟶ Z) (d₀ : Δ[1] ⟶ Z)
    {x y y' z : Tops.{u} _⦋0⦌}
    {i : Edge x y} {k : Edge y z} {g : Edge x y'} {r : Edge y' z} {l : Edge x z}
    (lo : Edge.CompStruct i k l) (up : Edge.CompStruct g r l)
    {v : ambientOppositeQuasicategories.{u + 1}}
    {v₀ : ambientOppositeQuasicategories.{u + 1}} (hd : straighteningEdgeLabel p ambientLabel d₀ = v₀)
    (hv : v₀ = op (catInfinity.vertexEquiv z.1))
    (hn : v = op (catInfinity.vertexEquiv x.1))
    (pt : (ambientPresheaf.{u + 1}.value v) _⦋0⦌)
    {A : HomotopyCategory (catInfinity.vertexEquiv x.1).1}
    (hA : A = HomotopyCategory.mk
      (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hn)).app (op ⦋0⦌) pt)))
    {D : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    (hs : D = (joinedValueDownFunctor hv).obj (.mk (mixedEdgeSrc p m d₀ hd)))
    (side : D ⟶ (mapHomotopyCategory (edgeInverseImage i) ⋙
      mapHomotopyCategory (edgeInverseImage k)).obj A)
    (across : D ⟶ (mapHomotopyCategory (edgeInverseImage g) ⋙
      mapHomotopyCategory (edgeInverseImage r)).obj A) : Prop :=
    ∃ ht : (joinedValueDownFunctor hv).obj (.mk (mixedEdgeTgt p m d₀ hd)) =
        (mapHomotopyCategory (edgeInverseImage l)).obj A,
      FaceCoordinates (joinedValueDownFunctor hv) (mixedEdge p m d₀ hd) hs ht side
        ((legIso lo).inv.app A) ∧
      side = (eqToHom hs ≫ (joinedValueDownFunctor hv).map (homMk (mixedEdge p m d₀ hd)) ≫
        eqToHom ht) ≫ (legIso lo).inv.app A ∧
      PointedSingleFaceCoordinates p m t' d₀ hd up hv hn pt hs
        (ht.trans (congrArg (mapHomotopyCategory (edgeInverseImage l)).obj hA))
        (across ≫ eqToHom (congrArg (mapHomotopyCategory (edgeInverseImage g) ⋙
          mapHomotopyCategory (edgeInverseImage r)).obj hA))

/-- Use the pointed pair once. The across face remains in the same coordinates,
with its side arbitrary. Transport the final point back to the reader's object. -/
private theorem PairedPointedFaceCoordinates.lower
    {Z : SSet.{u + 2}} {p : Z ⟶ ambientOppositeCatInfinity.{u + 1}}
    {m : Over.mk p ⟶ ambientUniversalProjection.{u + 1}}
    {t t' : (Δ[2] : SSet.{u + 2}) ⟶ Z} {d₀ : Δ[1] ⟶ Z}
    {x y y' z : Tops.{u} _⦋0⦌}
    {i : Edge x y} {k : Edge y z} {g : Edge x y'} {r : Edge y' z} {l : Edge x z}
    {lo : Edge.CompStruct i k l} {up : Edge.CompStruct g r l}
    {v : ambientOppositeQuasicategories.{u + 1}}
    {v₀ : ambientOppositeQuasicategories.{u + 1}} {hd : straighteningEdgeLabel p ambientLabel d₀ = v₀}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hn : v = op (catInfinity.vertexEquiv x.1)}
    {pt : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    (pair : PairedPointedFaceCoordinates p m t t' d₀ hd lo up hv hn pt)
    {A : HomotopyCategory (catInfinity.vertexEquiv x.1).1}
    (hA : A = HomotopyCategory.mk
      (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hn)).app (op ⦋0⦌) pt)))
    {D : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    (hs : D = (joinedValueDownFunctor hv).obj (.mk (mixedEdgeSrc p m d₀ hd)))
    (side : D ⟶ (mapHomotopyCategory (edgeInverseImage i) ⋙
      mapHomotopyCategory (edgeInverseImage k)).obj A)
    (across : D ⟶ (mapHomotopyCategory (edgeInverseImage g) ⋙
      mapHomotopyCategory (edgeInverseImage r)).obj A)
    (sides : PointedSide p m t d₀ hd hv side) :
    LowerPair (m := m) t' d₀ lo up hd hv hn pt hA hs side across := by
  subst A
  obtain ⟨ht, down, upper⟩ := pair hs side across
  have face := down.of_side sides
  refine ⟨ht, face, faceCoordinates_eq _ _ hs ht face, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact upper
end

private theorem lower_initial_vertex {Z : SSet.{v}} (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Z) :
    stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L =
      stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ lowerTriangle ≫ L := by
  rw [← triangle_one_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ upperTriangle ≫ L)
    (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl)

section
variable {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
  {e : Δ[1] ⟶ Base.{u + 2}} {U V W N Z : SSet.{u + 2}}
  {I : HomotopyCategory U ⥤ HomotopyCategory W}
  {G : HomotopyCategory U ⥤ HomotopyCategory V}
  {J : HomotopyCategory V ⥤ HomotopyCategory N}
  {K : HomotopyCategory W ⥤ HomotopyCategory N}
  (d : LiftedShiftCornerComparisons X e I G J K) (y : HomotopyCategory U)
  {q : Z ⟶ Base} (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
  (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z)

attribute [local irreducible] PointedSingleFaceCoordinates InEndpoints
  SSet.hoFunctor coherentNerveVertexEquiv rTopEt rTopToLTopOp

/-- The lower conjunct required by `LiftedShiftCornerComparisons.cornerFaces`,
with the other pointed face available for any across side on the same diagonal. -/
private def LiftedShiftCornerComparisons.LowerPointAt : Prop :=
  let p := q ≫ inverseImages X
  let s := reverseShift (shiftOpSquare X e)
  let A := d.downA.obj y
  let D := d.downD.obj (K.obj (I.obj y))
  let k := mapHomotopyCategory (edgeInverseImage (lTopSqHoriz s 1))
  let gr := mapHomotopyCategory (edgeInverseImage (lTopSqHoriz s 0)) ⋙
    mapHomotopyCategory (edgeInverseImage (lTopSqVert s 1))
  let d₀ := stdSimplex.δ 1 ≫ lowerTriangle ≫ L
  let xn := universalPoint (inverseImages X) (node e 1 1)
  let hn := (shiftCornerNodes X e).1
  ∃ (hc : squareFinalCorner L ≫ p = xn)
    (hv : straighteningEdgeLabel p ambientLabel d₀ = shiftCornerLabel X e 1 1),
    let pt := SSet.yonedaEquiv (readPoint xn m (squareFinalCorner L) hc)
    let F := joinedValueDownFunctor (C₂ := shiftCornerQuasicategory X e 1 1) hv
    ∃ (hA : A = HomotopyCategory.mk (ULift.down
          ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hn)).app (op ⦋0⦌) pt)))
      (hs : D = F.obj (.mk (mixedEdgeSrc p m d₀ rfl))),
      ∀ across : D ⟶ gr.obj A,
        LowerPair (m := m) (lowerTriangle ≫ L) d₀ (lTopSqDownComp s) (lTopSqAcrossComp s)
          rfl hv hn pt hA hs (d.downCK.hom.app (I.obj y) ≫ k.map (d.downCI.hom.app y)) across

private theorem LiftedShiftCornerComparisons.pointedSideOfRow
    {t : Δ[2] ⟶ Z} {d₀ : Δ[1] ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hd : straighteningEdgeLabel (q ≫ inverseImages X) ambientLabel d₀ = v₀)
    (hv : v₀ = shiftCornerLabel X e 1 1)
    (he : (stdSimplex.δ (2 : Fin 3) ≫ t) ≫ (q ≫ inverseImages X) = row e 0 ≫ inverseImages X)
    (hck : MixedComponent (q ≫ inverseImages X) m (stdSimplex.δ (2 : Fin 3) ≫ t)
      (w := shiftCornerLabel X e 1 1) (d.ck.hom.app (I.obj y)))
    (hci : MixedComponent (q ≫ inverseImages X) m (stdSimplex.δ (0 : Fin 3) ≫ t)
      (w := shiftCornerLabel X e 0 1) (d.ci.hom.app y)) :
      PointedSide (q ≫ inverseImages X) m t d₀ hd (C := shiftCornerQuasicategory X e 1 1) hv
        (d.downCK.hom.app (I.obj y) ≫ (mapHomotopyCategory
          (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1))).map
            (d.downCI.hom.app y)) := by
  exact fun hf hx hy h₀ h₁ ↦ d.lower_mixed_side y he hck hci hv hf hx hy h₀ h₁

attribute [local irreducible] PointedSide
private theorem LiftedShiftCornerComparisons.pointedSide
    (hL : L ≫ q = square e)
    (hck : MixedComponent (q ≫ inverseImages X) m (stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L)
      (w := shiftCornerLabel X e 1 1) (d.ck.hom.app (I.obj y)))
    (hci : MixedComponent (q ≫ inverseImages X) m (stdSimplex.δ (0 : Fin 3) ≫ upperTriangle ≫ L)
      (w := shiftCornerLabel X e 0 1) (d.ci.hom.app y)) :
    let p := q ≫ inverseImages X
    let d₀ := stdSimplex.δ 1 ≫ lowerTriangle ≫ L
    ∀ hv : straighteningEdgeLabel p ambientLabel d₀ = shiftCornerLabel X e 1 1,
      PointedSide p m (upperTriangle ≫ L) d₀ rfl (C := shiftCornerQuasicategory X e 1 1) hv
        (d.downCK.hom.app (I.obj y) ≫ (mapHomotopyCategory
          (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1))).map
            (d.downCI.hom.app y)) := by
  intro p d₀ hv
  have he : (stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L) ≫ (q ≫ inverseImages X) =
      row e 0 ≫ inverseImages X := by
    rw [← Category.assoc]
    exact congrArg (· ≫ inverseImages X) (by rw [Category.assoc, Category.assoc, hL,
      (shiftTriangleSides e).2.2.1])
  exact d.pointedSideOfRow y m (d₀ := d₀) rfl hv he hck hci

attribute [local irreducible] LowerPair PairedPointedFaceCoordinates

private theorem LiftedShiftCornerComparisons.lowerPointOfComponents
    (hL : L ≫ q = square e)
    (hA : d.A.obj y = (labelMap (shiftCornerNodes X e).1).obj (.mk (SSet.yonedaEquiv
      (readPoint (universalPoint (inverseImages X) (node e 1 1)) m (squareFinalCorner L)
        (squareFinalCorner_base q e (inverseImages X) L hL)))))
    (hck : MixedComponent (q ≫ inverseImages X) m (stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L)
      (w := shiftCornerLabel X e 1 1) (d.ck.hom.app (I.obj y)))
    (hci : MixedComponent (q ≫ inverseImages X) m (stdSimplex.δ (0 : Fin 3) ≫ upperTriangle ≫ L)
      (w := shiftCornerLabel X e 0 1) (d.ci.hom.app y)) :
    d.LowerPointAt y m L := by
  refine (shiftPointedFaceCoordinates X q e m L hL).elim fun hc h ↦
    h.elim fun hv h ↦ h.elim fun hn pair ↦ ?_
  have hs := congrArg (rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)).obj
    (hck.source (lower_initial_vertex L) hv)
  have ha := (congrArg (rightValueDownFunctor (shiftCornerQuasicategory X e 0 0)).obj hA).trans
    (lower_read_down (C := shiftCornerQuasicategory X e 0 0) hn
      (SSet.yonedaEquiv (readPoint _ m (squareFinalCorner L) hc)))
  refine ⟨hc, hv, ha, hs, ?_⟩
  intro across
  refine pair.lower (D := d.downD.obj (K.obj (I.obj y))) (A := d.downA.obj y) ha hs
    (d.downCK.hom.app (I.obj y) ≫ (mapHomotopyCategory
      (edgeInverseImage (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1))).map
        (d.downCI.hom.app y)) across ?_
  exact d.pointedSide y m L hL hck hci hv
end

/-- The CI cylinder formula includes its actual final reader point. The
last cast is the column action on this point identification. -/
private def PointedMixedComponent {Z : SSet.{v + 1}}
    (p : Z ⟶ ambientOppositeCatInfinity.{v})
    (m : Over.mk p ⟶ ambientUniversalProjection.{v}) (g : Δ[1] ⟶ Z)
    {w w' : ambientOppositeQuasicategories.{v}}
    (R : HomotopyCategory (rightDiagram.value w') ⥤ HomotopyCategory (rightDiagram.value w))
    (x : HomotopyCategory (rightDiagram.value w'))
    {a : HomotopyCategory (rightDiagram.value w)} {b : HomotopyCategory (rightDiagram.value w')}
    (β : a ⟶ R.obj b) : Prop :=
  ∃ (hb : b = x) (hg : straighteningEdgeLabel p ambientLabel g = w)
    (hs : a = HomotopyCategory.mk (mixedEdgeSrc p m g hg))
    (ht : HomotopyCategory.mk (mixedEdgeTgt p m g hg) = R.obj x),
    β = eqToHom hs ≫ homMk (mixedEdge p m g hg) ≫ eqToHom ht ≫ eqToHom (congrArg R.obj hb.symm)

private theorem PointedMixedComponent.read {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}}
    {m : Over.mk p ⟶ ambientUniversalProjection.{v}} {g : Δ[1] ⟶ Z}
    {w w' : ambientOppositeQuasicategories.{v}}
    {R : HomotopyCategory (rightDiagram.value w') ⥤ HomotopyCategory (rightDiagram.value w)}
    {x : HomotopyCategory (rightDiagram.value w')}
    {a : HomotopyCategory (rightDiagram.value w)} {b : HomotopyCategory (rightDiagram.value w')}
    {β : a ⟶ R.obj b} (h : PointedMixedComponent p m g R x β) :
    b = x ∧ MixedComponent p m g β := by
  obtain ⟨hb, hg, hs, ht, eq⟩ := h
  rw [eqToHom_trans] at eq
  exact ⟨hb, hg, hs, ht.trans (congrArg R.obj hb.symm), eq⟩

private theorem MixedComponent.of_edge_eq {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}} {m : Over.mk p ⟶ ambientUniversalProjection.{v}}
    {f g : Δ[1] ⟶ Z} {w : ambientOppositeQuasicategories.{v}}
    {a b : HomotopyCategory (rightDiagram.value w)} {α : a ⟶ b}
    (h : MixedComponent p m g α) (he : f = g) : MixedComponent p m f α :=
  he.symm ▸ h

attribute [local irreducible] MixedComponent PointedMixedComponent
  LiftedShiftCornerComparisons.LowerPointAt SSet.hoFunctor coherentNerveVertexEquiv rTopEt rTopToLTopOp

/-- On the actual lifted component, the row cylinder at I(y) and the column
cylinder at y give the lower leg of the given reversed shift square.
The only component data are the two individual mixed-edge formulas. -/
private theorem liftedComponent_lowerPoint
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    {M' : SSet.{u + 2}} (P : M' ⟶ pullback q (row e 1)) (s : M' ⟶ Z)
    (hf : IsCartesianFibration (pullback.snd q (row e 1)))
    (hf' : IsCartesianFibration (P ≫ pullback.snd q (row e 1)))
    {r : correspondenceFiber (pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (pullback.snd q (row e 1)) 0}
    {r' : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0}
    (hr : (strictIntervalCorrespondence (pullback.snd q (row e 1))).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ pullback.snd q (row e 1))).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P (pullback.snd q (row e 1)) i,
      mapHomotopyCategory (correspondenceFiberMap P (pullback.snd q (row e 1)) i) ⊣
        mapHomotopyCategory G)
    (J : ∀ i, correspondenceFiber (pullback.snd q (row e 1)) i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z)
    (hSq : L ≫ q = square e)
    (hL : LiftedComponent P (pullback.snd q (row e 1)) hf hf' hr hr' a q e
      s (pullback.fst q (row e 1)) J y L)
    (d : LiftedShiftCornerComparisons X e (mapHomotopyCategory (a 1).1)
      (mapHomotopyCategory r) (mapHomotopyCategory (a 0).1) (mapHomotopyCategory r'))
    (hck : MixedComponent (q ≫ inverseImages X) m
      (SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ pullback.snd q (row e 1))
        hr'.choose ((a 1).1.app (op ⦋0⦌) y)).map s).edge)
      (w := shiftCornerLabel X e 1 1)
      (d.ck.hom.app ((mapHomotopyCategory (a 1).1).obj (.mk y))))
    (hci : PointedMixedComponent (q ≫ inverseImages X) m (intervalEdge y ≫ J 1)
      (w := shiftCornerLabel X e 0 1) (w' := shiftCornerLabel X e 0 0)
      (mapHomotopyCategory (rightFunctor (column e 1 ≫ inverseImages X) d.hx_ci d.hy_ci))
      ((labelMap (shiftCornerNodes X e).1).obj (.mk (SSet.yonedaEquiv
        (readPoint (universalPoint (inverseImages X) (node e 1 1)) m
          (SSet.const y ≫ intoTotal q e 1 (pullback.snd q (row e 1)) 1)
          (rowVertexBase q e (inverseImages X) 1 (pullback.snd q (row e 1)) rfl 1 (SSet.const y))))))
      (b := d.A.obj (.mk y)) (d.ci.hom.app (.mk y))) :
    d.LowerPointAt (.mk y) m L := by
  have hp := liftedComponent_readPoint_eq_rowVertex X q e m P s hf hf' hr hr' a J y L hSq hL
  obtain ⟨_, _, _, _, _, _, hj, _, _, _, _, hrow, _, _, hcol⟩ := hL
  exact d.lowerPointOfComponents (.mk y) m L hSq
    (hci.read.1.trans (congrArg (fun z ↦ (labelMap (shiftCornerNodes X e).1).obj
      (.mk (SSet.yonedaEquiv z))) hp.symm))
    (hck.of_edge_eq ((upperTriangle_two_comp L).trans hrow))
    (hci.read.2.of_edge_eq ((upperTriangle_zero_comp L).trans (hcol.trans hj)))

end
end HigherToposTheory.ShiftSection
