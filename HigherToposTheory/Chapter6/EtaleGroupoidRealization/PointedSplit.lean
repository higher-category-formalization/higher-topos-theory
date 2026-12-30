module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointedLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedSides
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellVertical
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FacePoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ReverseFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierTop
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PrismApply
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMateClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles

/-!
HTT Theorem 6.3.5.13 Step `(b″)`, printed pp. 623–626.
Terminal shift comparison following Jacob Lurie's shift argument and
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

Transport the transposed fiber edge along the diagonal's label equality and
move its endpoint casts through the down functor. The split and unsplit
coordinates keep the same diagonal, top evaluation and inverse leg.
-/

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open AugmentedSimplexCategory (inl')
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.ShiftSection

open MarkedSSet SimplicialPresheaf.Correspondence
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open DisjointCoproductPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Transporting `eqToHom` and `.ofEq` casts through `joinedValueDownFunctor` -/

private theorem eq_eqToHom_self_comp {C : Type*} [Category* C] {X Y : C}
    (f : X ⟶ Y) (p : X = X) (q : Y = Y) :
    f = eqToHom p ≫ f ≫ eqToHom q := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem functor_map_homMk_ofEq
    {K : SSet.{w}} {N : SSet.{v}} (F : HomotopyCategory K ⥤ HomotopyCategory N)
    {a b a' b' : K _⦋0⦌} (d : Edge a b) (ha : a = a') (hb : b = b') :
    F.map (homMk (d.ofEq ha hb)) =
      eqToHom (congrArg (fun p ↦ F.obj (HomotopyCategory.mk p)) ha.symm) ≫
        F.map (homMk d) ≫
        eqToHom (congrArg (fun p ↦ F.obj (HomotopyCategory.mk p)) hb) := by
  subst ha hb
  rw [edge_ofEq_rfl]
  exact eq_eqToHom_self_comp _ rfl rfl

private theorem homMk_short_comp_eq_split {K : SSet.{w}}
    {xl yl xu yu xj yj ar br s : K _⦋0⦌}
    (l : Edge xl yl) (u : Edge xu yu) (j : Edge xj yj) (r : Edge ar br)
    (hs_v : xl = xu) (ht_v : yl = yj) (hm_v : xj = yu)
    (hx_l : xl = s) (ha_r : ar = yl)
    (hv_eq : homMk (l.ofEq hs_v ht_v) = homMk u ≫ homMk (j.ofEq hm_v rfl)) :
    homMk (l.ofEq hx_l rfl) ≫ homMk (r.ofEq ha_r rfl) =
      (homMk (u.ofEq (hs_v.symm.trans hx_l) rfl) ≫ homMk (j.ofEq hm_v rfl)) ≫
        homMk (r.ofEq (ha_r.trans ht_v) rfl) := by
  subst hs_v ht_v hm_v hx_l ha_r
  simp only [edge_ofEq_rfl] at hv_eq ⊢
  rw [hv_eq]

private theorem functor_map_edge_eqToHom_rfl
    {α : Type*} (V : α → SSet.{w}) {v₀ : α} {N : SSet.{v}}
    (F : HomotopyCategory (V v₀) ⥤ HomotopyCategory N)
    {a b : (V v₀) _⦋0⦌} (d : Edge a b)
    (pa : F.obj (HomotopyCategory.mk ((eqToHom (congrArg V (rfl : v₀ = v₀))).app (op ⦋0⦌) a)) =
      F.obj (HomotopyCategory.mk a))
    (pb : F.obj (HomotopyCategory.mk b) =
      F.obj (HomotopyCategory.mk ((eqToHom (congrArg V (rfl : v₀ = v₀))).app (op ⦋0⦌) b))) :
    F.map (homMk (d.map (eqToHom (congrArg V (rfl : v₀ = v₀))))) =
      eqToHom pa ≫ F.map (homMk d) ≫ eqToHom pb := by
  have he : eqToHom (congrArg V (rfl : v₀ = v₀)) = 𝟙 (V v₀) := eqToHom_refl _ _
  revert pa pb
  rw [he]
  intro pa pb
  rw [edge_map_id]
  exact eq_eqToHom_self_comp (F.map (homMk d)) pa pb

private theorem functor_map_edge_eqToHom_ofEq_rfl
    {α : Type*} (V : α → SSet.{w}) {v₀ : α} {N : SSet.{v}}
    (F : HomotopyCategory (V v₀) ⥤ HomotopyCategory N)
    {a b x' y' : (V v₀) _⦋0⦌} (d : Edge a b)
    (hx : (eqToHom (congrArg V (rfl : v₀ = v₀))).app (op ⦋0⦌) a = x')
    (hy : (eqToHom (congrArg V (rfl : v₀ = v₀))).app (op ⦋0⦌) b = y')
    (pa : F.obj (HomotopyCategory.mk x') = F.obj (HomotopyCategory.mk a))
    (pb : F.obj (HomotopyCategory.mk b) = F.obj (HomotopyCategory.mk y')) :
    F.map (homMk ((d.map (eqToHom (congrArg V (rfl : v₀ = v₀)))).ofEq hx hy)) =
      eqToHom pa ≫ F.map (homMk d) ≫ eqToHom pb := by
  subst hx hy
  rw [edge_ofEq_rfl]
  exact functor_map_edge_eqToHom_rfl V F d pa pb

/-- Functor-level transport moving `mapHomotopyCategory (eqToHom ...)` through
`joinedValueDownFunctor`. -/
private theorem mapHomotopyCategory_eqToHom_comp_joinedValueDownFunctor
    {v₁ v₂ : ambientOppositeQuasicategories.{u + 1}} {C₂ : SmallQuasicategory.{u + 1}}
    (h₁₂ : v₁ = v₂) (hv₁ : v₁ = op C₂) (hv₂ : v₂ = op C₂) :
    mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value h₁₂)) ⋙
      joinedValueDownFunctor hv₂ =
      joinedValueDownFunctor hv₁ := by
  subst h₁₂
  obtain rfl : hv₁ = hv₂ := Subsingleton.elim _ _
  rw [eqToHom_refl]
  have hid : mapHomotopyCategory (𝟙 (ambientPresheaf.{u + 1}.value v₁)) =
      𝟭 (HomotopyCategory (ambientPresheaf.{u + 1}.value v₁)) :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  rw [hid]
  rfl

/-! ### 1a. The transport lemma for an arbitrary family of down functors

The family `Φ v h` stands for `joinedValueDownFunctor h`. Stating the transport
for an arbitrary family keeps the casts first-order; the concrete statements
below instantiate it with `Φ := fun _ h ↦ joinedValueDownFunctor h`. -/

section family
universe w₁ w₂
variable {α : Type*} (V : α → SSet.{w₁}) {c : α} {N : SSet.{w₂}}
  (Φ : ∀ v : α, v = c → (HomotopyCategory (V v) ⥤ HomotopyCategory N))

/-- Object-level transport of `eqToHom (congrArg V h₁₀)` through the family. -/
private theorem family_obj_eqToHom_app {v₁ v₀ : α} (h₁₀ : v₁ = v₀) (hv₁ : v₁ = c) (hv : v₀ = c)
    (p : (V v₁) _⦋0⦌) :
    (Φ v₀ hv).obj (HomotopyCategory.mk ((eqToHom (congrArg V h₁₀)).app (op ⦋0⦌) p)) =
      (Φ v₁ hv₁).obj (HomotopyCategory.mk p) := by
  subst h₁₀
  rfl

/-- Arrow-level transport of `eqToHom (congrArg V h₁₀)` and `.ofEq` through the family. -/
private theorem family_map_edge_eqToHom_ofEq {v₁ v₀ : α} (h₁₀ : v₁ = v₀) (hv₁ : v₁ = c)
    (hv : v₀ = c) {a b : (V v₁) _⦋0⦌} (d : Edge a b) {x' y' : (V v₀) _⦋0⦌}
    (hx : (eqToHom (congrArg V h₁₀)).app (op ⦋0⦌) a = x')
    (hy : (eqToHom (congrArg V h₁₀)).app (op ⦋0⦌) b = y')
    (h_src : (Φ v₀ hv).obj (HomotopyCategory.mk x') = (Φ v₁ hv₁).obj (HomotopyCategory.mk a))
    (h_tgt : (Φ v₁ hv₁).obj (HomotopyCategory.mk b) = (Φ v₀ hv).obj (HomotopyCategory.mk y')) :
    (Φ v₀ hv).map (homMk ((d.map (eqToHom (congrArg V h₁₀))).ofEq hx hy)) =
      eqToHom h_src ≫ (Φ v₁ hv₁).map (homMk d) ≫ eqToHom h_tgt := by
  subst h₁₀
  exact functor_map_edge_eqToHom_ofEq_rfl V (Φ _ hv₁) d hx hy h_src h_tgt

/-- The split three-factor boundary on a fixed diagonal, with the first factor
read through the family at `v_s₀` and the casts moved through `Φ`. -/
private theorem family_split_transport {v_s₀ v₀ : α} (hv_s₀ : v_s₀ = v₀) (hv_s₀' : v_s₀ = c)
    (hv : v₀ = c) {s x₁ y₁ ar br : (V v₀) _⦋0⦌} {xu yu : (V v_s₀) _⦋0⦌}
    (u_fib : Edge xu yu) (second : Edge x₁ y₁) (right : Edge ar br)
    (hx_u : (eqToHom (congrArg V hv_s₀)).app (op ⦋0⦌) xu = s)
    (hm_v : x₁ = (eqToHom (congrArg V hv_s₀)).app (op ⦋0⦌) yu) (ha_jr : ar = y₁)
    {A₁ A₂ C₀ : HomotopyCategory N} (φ : A₁ ⟶ A₂)
    (h₁ : A₁ = (Φ v_s₀ hv_s₀').obj (HomotopyCategory.mk xu))
    (h₂ : A₂ = (Φ v_s₀ hv_s₀').obj (HomotopyCategory.mk yu))
    (hφ : φ = eqToHom h₁ ≫ (Φ v_s₀ hv_s₀').map (homMk u_fib) ≫ eqToHom h₂.symm)
    (hsA : A₁ = (Φ v₀ hv).obj (HomotopyCategory.mk s))
    (h_mid : A₂ = (Φ v₀ hv).obj (HomotopyCategory.mk x₁))
    (hj : (Φ v₀ hv).obj (HomotopyCategory.mk y₁) = (Φ v₀ hv).obj (HomotopyCategory.mk ar))
    (hb : (Φ v₀ hv).obj (HomotopyCategory.mk br) = C₀) (side : A₁ ⟶ C₀)
    (hSide : side = (φ ≫ eqToHom h_mid ≫ (Φ v₀ hv).map (homMk second)) ≫
        eqToHom hj ≫ (Φ v₀ hv).map (homMk right) ≫ eqToHom hb) :
    side =
      eqToHom hsA ≫
        (((Φ v₀ hv).map (homMk ((u_fib.map (eqToHom (congrArg V hv_s₀))).ofEq hx_u rfl)) ≫
            (Φ v₀ hv).map (homMk (second.ofEq hm_v rfl))) ≫
          (Φ v₀ hv).map (homMk (right.ofEq ha_jr rfl))) ≫ eqToHom hb := by
  have h_src : (Φ v₀ hv).obj (HomotopyCategory.mk s) =
      (Φ v_s₀ hv_s₀').obj (HomotopyCategory.mk xu) :=
    hsA.symm.trans h₁
  have h_tgt : (Φ v_s₀ hv_s₀').obj (HomotopyCategory.mk yu) =
      (Φ v₀ hv).obj (HomotopyCategory.mk ((eqToHom (congrArg V hv_s₀)).app (op ⦋0⦌) yu)) :=
    (family_obj_eqToHom_app V Φ hv_s₀ hv_s₀' hv yu).symm
  rw [family_map_edge_eqToHom_ofEq V Φ hv_s₀ hv_s₀' hv u_fib hx_u rfl h_src h_tgt,
    functor_map_homMk_ofEq (Φ v₀ hv) second hm_v rfl,
    functor_map_homMk_ofEq (Φ v₀ hv) right ha_jr rfl, hSide, hφ]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans_assoc]

end family

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
/-- Read the two factorizations using the very same top edge and diagonal. -/
private theorem splitAndFaceCoordinates_of_verticalTop
    {K : SSet.{w}} {N : SSet.{v}} (F : HomotopyCategory K ⥤ HomotopyCategory N)
    {s t xl yl xu yu xj yj ar br : K _⦋0⦌}
    (δ : Edge s t) (l : Edge xl yl) (u : Edge xu yu) (j : Edge xj yj) (r : Edge ar br)
    (path : Δ[1] ⟶ K) (hd : DiagonalEquation l r (homMk δ) path)
    (hs : xl = xu) (he : yl = yj) (hm : xj = yu)
    (eq : homMk (l.ofEq hs he) = homMk u ≫ homMk (j.ofEq hm rfl))
    (hx : xl = s) (ha : ar = yl)
    {A B C : HomotopyCategory N} (hsA : A = F.obj (.mk s))
    (ht : F.obj (.mk t) = B) (hb : F.obj (.mk br) = C)
    (side : A ⟶ C) (leg : B ⟶ C)
    (top : ∀ d : Edge t br, SSet.yonedaEquiv.symm d.edge = path →
      F.map (homMk d) ≫ eqToHom hb = eqToHom ht ≫ leg)
    (h : side = eqToHom hsA ≫
      ((F.map (homMk (u.ofEq (hs.symm.trans hx) rfl)) ≫ F.map (homMk (j.ofEq hm rfl))) ≫
        F.map (homMk (r.ofEq (ha.trans he) rfl))) ≫ eqToHom hb) :
    SplitFaceCoordinates F δ hsA ht side leg ∧ FaceCoordinates F δ hsA ht side leg := by
  refine ⟨⟨xu, yu, xj, yj, ar, br, u, j, r, path, hs.symm.trans hx, hm, ha.trans he, hb,
    splitDiagonalEquation l u j r (homMk δ) path hd hs he hm eq, h, top⟩,
    ⟨xl, yl, ar, br, l, r, path, hx, ha, hb, hd, ?_, top⟩⟩
  rw [homMk_short_comp_eq_split l u j r hs he hm hx ha eq, Functor.map_comp, Functor.map_comp]
  exact h

section
variable {K K' : SSet.{w}} {N : SSet.{v}}
  (F : HomotopyCategory K ⥤ HomotopyCategory N)
  {s t : K _⦋0⦌} (δ : Edge s t)
  {T C : HomotopyCategory N} (ht : F.obj (.mk t) = T) (leg : T ⟶ C)

/-- Reading of the row-0 edge followed by the acted-on column-1 edge. -/
private def DownReading {x y a b : K _⦋0⦌} (l : Edge x y) (r : Edge a b) : Prop :=
  ∃ (hs : F.obj (.mk s) = F.obj (.mk x)) (hm : F.obj (.mk y) = F.obj (.mk a))
    (hb : F.obj (.mk b) = C),
    ∀ {A : HomotopyCategory N} (h : A = F.obj (.mk s)) (side : A ⟶ C),
      side = (eqToHom (h.trans hs) ≫ F.map (homMk l)) ≫
        (eqToHom hm ≫ F.map (homMk r) ≫ eqToHom hb) →
      FaceCoordinates F δ h ht side leg

/-- Reading of the transposed fiber edge, column 0 and the acted-on row 1.
The first map can be supplied with the endpoints of the original component. -/
private def AcrossReading (G : HomotopyCategory K' ⥤ HomotopyCategory N)
    {x y : K' _⦋0⦌} (u : Edge x y)
    {a b c d : K _⦋0⦌} (j : Edge a b) (r : Edge c d)
    {A B : HomotopyCategory N} (φ : A ⟶ B) : Prop :=
  ∃ (hs : F.obj (.mk s) = G.obj (.mk x)) (hm : G.obj (.mk y) = F.obj (.mk a))
    (hj : F.obj (.mk b) = F.obj (.mk c)) (hr : F.obj (.mk d) = C),
    ∀ (h₀ : A = G.obj (.mk x)) (h₁ : B = G.obj (.mk y)),
      φ = eqToHom h₀ ≫ G.map (homMk u) ≫ eqToHom h₁.symm →
      let h := h₀.trans hs.symm
      ∀ (side : A ⟶ C), side = (φ ≫ eqToHom (h₁.trans hm) ≫ F.map (homMk j)) ≫
        (eqToHom hj ≫ F.map (homMk r) ≫ eqToHom hr) →
        SplitFaceCoordinates F δ h ht side leg ∧ FaceCoordinates F δ h ht side leg

private theorem downReading_of_diagonal {x y a b : K _⦋0⦌} (l : Edge x y) (r : Edge a b)
    (path : Δ[1] ⟶ K) (hd : DiagonalEquation l r (homMk δ) path)
    (hb : F.obj (.mk b) = C)
    (top : ∀ d : Edge t b, SSet.yonedaEquiv.symm d.edge = path →
      F.map (homMk d) ≫ eqToHom hb = eqToHom ht ≫ leg) :
    DownReading F δ ht leg l r := by
  obtain ⟨hx, ha, e, he, eq⟩ := hd
  refine ⟨congrArg (fun p ↦ F.obj (.mk p)) hx.symm,
    congrArg (fun p ↦ F.obj (.mk p)) ha.symm, hb, ?_⟩
  intro A h side hside
  refine ⟨x, y, a, b, l, r, path, hx, ha, hb, ⟨hx, ha, e, he, eq⟩, ?_, top⟩
  rw [hside, Functor.map_comp, functor_map_homMk_ofEq F l hx rfl,
    functor_map_homMk_ofEq F r ha rfl]
  simp only [eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans_assoc]

end

/-- Transport through the same family as the diagonal functor. Only the first
factor changes fibers. The second and third factors stay in the diagonal fiber. -/
private theorem acrossReading_of_diagonal
    {α : Type*} (V : α → SSet.{w}) {c : α} {N : SSet.{v}}
    (Φ : ∀ i : α, i = c → (HomotopyCategory (V i) ⥤ HomotopyCategory N))
    {i k : α} (h : i = k) (hk : k = c)
    {s t xl yl a b p q : (V k) _⦋0⦌} {x y : (V i) _⦋0⦌}
    (δ : Edge s t) (l : Edge xl yl) (u : Edge x y) (j : Edge a b) (r : Edge p q)
    (path : Δ[1] ⟶ V k) (hd : DiagonalEquation l r (homMk δ) path)
    (hs : xl = (eqToHom (congrArg V h)).app (op ⦋0⦌) x)
    (he : yl = b) (hm : a = (eqToHom (congrArg V h)).app (op ⦋0⦌) y)
    (eq : homMk (l.ofEq hs he) =
      homMk (u.map (eqToHom (congrArg V h))) ≫ homMk (j.ofEq hm rfl))
    {T C : HomotopyCategory N} (ht : (Φ k hk).obj (.mk t) = T)
    (hb : (Φ k hk).obj (.mk q) = C) (leg : T ⟶ C)
    (top : ∀ d : Edge t q, SSet.yonedaEquiv.symm d.edge = path →
      (Φ k hk).map (homMk d) ≫ eqToHom hb = eqToHom ht ≫ leg)
    {A B : HomotopyCategory N} (φ : A ⟶ B) :
    AcrossReading (Φ k hk) δ ht leg (Φ i (h.trans hk)) u j r φ := by
  obtain ⟨hx, ha, e, he', eq'⟩ := hd
  let hi := h.trans hk
  have hu := hs.symm.trans hx
  have hj := ha.trans he
  have src := (congrArg (fun p ↦ (Φ k hk).obj (.mk p)) hu.symm).trans
    (family_obj_eqToHom_app V Φ h hi hk x)
  have tgt := (family_obj_eqToHom_app V Φ h hi hk y).symm.trans
    (congrArg (fun p ↦ (Φ k hk).obj (.mk p)) hm.symm)
  have mid := congrArg (fun p ↦ (Φ k hk).obj (.mk p)) hj.symm
  refine ⟨src, tgt, mid, hb, ?_⟩
  intro h₀ h₁ hφ hsA side hside
  exact splitAndFaceCoordinates_of_verticalTop (Φ k hk) δ l (u.map (eqToHom (congrArg V h)))
    j r path ⟨hx, ha, e, he', eq'⟩ hs he hm eq hx ha hsA ht hb side leg top
    (family_split_transport V Φ h hi hk u j r hu hm hj φ h₀ h₁ hφ hsA
      (h₁.trans tgt) mid hb side hside)

section
attribute [local irreducible] homotopyCategoryULiftDown
  coherentNerveVertexEquiv transposedFiberEdge
  SimplicialPresheaf.translateSimplex ambientOppositeEdgeFunctor
  FaceCoordinates SplitFaceCoordinates DiagonalEquation SplitDiagonalEquation
  edgeInverseImage legIso catInfinity.vertexEquiv
  lTopSqVertex lTopSqHoriz lTopSqVert lTopSqDiag lTopSqDownComp lTopSqAcrossComp reverseShift
  coherentStraighteningAdjunction coherentUnstraighteningHomEquiv straighteningLabel
  straighteningJoinedEdge straighteningJoinedVertex straighteningEdgeMorphism
  straighteningJoinedSimplex rTopEt rTopToLTopOp

/-- Object-level transport moving `(eqToHom (congrArg ambientPresheaf.value h₁₂)).app (op ⦋0⦌)`
through `joinedValueDownFunctor`. -/
private theorem joinedValueDownFunctor_obj_eqToHom_app
    {v₁ v₂ : ambientOppositeQuasicategories.{u + 1}} {C₂ : SmallQuasicategory.{u + 1}}
    (h₁₂ : v₁ = v₂) (hv₁ : v₁ = op C₂) (hv₂ : v₂ = op C₂)
    (p : (ambientPresheaf.{u + 1}.value v₁) _⦋0⦌) :
    (joinedValueDownFunctor hv₂).obj
      (HomotopyCategory.mk
        ((eqToHom (congrArg ambientPresheaf.{u + 1}.value h₁₂)).app (op ⦋0⦌) p)) =
      (joinedValueDownFunctor hv₁).obj (HomotopyCategory.mk p) := by
  subst h₁₂
  obtain rfl : hv₁ = hv₂ := Subsingleton.elim _ _
  rfl

/-! ### 2. Concrete single-face split on `PointedDiagonalLegAtReadPoint` and `VerticalClass` -/

attribute [local irreducible] DownReading AcrossReading SSet.hoFunctor

section
variable {Z : SSet.{u + 2}} (p : Z ⟶ ambientOppositeCatInfinity.{u + 1})
  (m : Over.mk p ⟶ ambientUniversalProjection.{u + 1})
  (d : Δ[1] ⟶ Z) {v : ambientOppositeQuasicategories.{u + 1}}
  (hd : straighteningEdgeLabel p ambientLabel d = v)
  {N : SmallQuasicategory.{u + 1}} (hv : v = op N)
  {T C : HomotopyCategory N.1}
  (ht : (joinedValueDownFunctor hv).obj (.mk (mixedEdgeTgt p m d hd)) = T) (leg : T ⟶ C)

/-- The down side uses the actual row 0 and column 1. -/
private def PointedNamedDownFaceCoordinates (row₀ col₁ : Δ[1] ⟶ Z) : Prop :=
  ∃ (hf : straighteningEdgeLabel p ambientLabel row₀ = v)
    (hx : op (ambientOppositeEdgeSource (row₀ ≫ p)) = v)
    (hy : op (ambientOppositeEdgeTarget (row₀ ≫ p)) =
      straighteningEdgeLabel p ambientLabel col₁),
    DownReading (joinedValueDownFunctor hv) (mixedEdge p m d hd) ht leg
      (mixedEdge p m row₀ hf) ((mixedEdge p m col₁ rfl).map (rightFunctor _ hx hy))

/-- The across side starts in the actual fiber over s₀. Retain the joined path
and its split equation in the diagonal fiber, as well as the cast-free input u. -/
private def PointedSplitAcrossCoordinates (f₀ col₀ row₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1})
    {A B : HomotopyCategory N.1} (φ : A ⟶ B) : Prop :=
  ∃ (h : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
    (hf : f₀ ≫ p = SSet.stdSimplex.σ 0 ≫ s₀)
    (hg : straighteningEdgeLabel p ambientLabel col₀ = v)
    (hx : op (ambientOppositeEdgeSource (col₀ ≫ p)) = v)
    (hy : op (ambientOppositeEdgeTarget (col₀ ≫ p)) =
      straighteningEdgeLabel p ambientLabel row₁),
    let u := transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf
    let j := mixedEdge p m col₀ hg
    let r := (mixedEdge p m row₁ rfl).map (rightFunctor (col₀ ≫ p) hx hy)
    let δ := mixedEdge p m d hd
    (∃ path, SplitDiagonalEquation (u.map (eqToHom (congrArg ambientPresheaf.value h)))
      j r (homMk δ) path) ∧
    AcrossReading (joinedValueDownFunctor hv) δ ht leg
      (joinedValueDownFunctor (h.trans hv)) u j r φ
end

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
private theorem PointedDiagonalLegAtReadPoint.namedDownFaceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    {t_down : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ row₀ col₁ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y_down z : Tops.{u} _⦋0⦌} {r_down : Edge x y_down} {e_down : Edge y_down z}
    {r' : Edge x z} {c_down : Edge.CompStruct r_down e_down r'}
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z}
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {hcorner : s_corner ≫ qχ = x_node}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)}
    (hAt : PointedDiagonalLegAtReadPoint qχ m t_down d₀ hv₀ c_down s_corner x_node hcorner hv hnode)
    (h_down2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ t_down = row₀)
    (h_down0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ t_down = col₁) :
    let F := joinedValueDownFunctor hv
    let p_corner := SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)
    let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner)
    ∃ (ht' : F.obj (HomotopyCategory.mk (mixedEdgeTgt qχ m d₀ hv₀)) =
        (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀)),
      PointedNamedDownFaceCoordinates qχ m d₀ hv₀ hv ht'
        ((legIso c_down).inv.app (.mk x₀)) row₀ col₁ := by
  subst row₀ col₁
  intro F p_corner x₀
  obtain ⟨_, _, _, hf₀, hx₀, hy₀, _, _, _, _, hDiag₀, hTop⟩ := hAt
  have hd := hDiag₀
  unfold DiagonalEquation at hd
  obtain ⟨_, _, d, hd, _⟩ := hd
  obtain ⟨ht, hb, _⟩ := (hTop d hd).map_cancel
  refine ⟨ht, hf₀, hx₀, hy₀, downReading_of_diagonal F (mixedEdge qχ m d₀ hv₀)
    ht _ _ _ _ hDiag₀ hb ?_⟩
  intro d' hd'
  obtain ⟨_, _, h⟩ := (hTop d' hd').map_cancel
  exact h

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
/-- Split the actual short edge over column 0 after the last edge has been
identified with row 1. Both readings use the supplied top path. -/
private theorem PointedSplitAcrossCoordinates.of_vertical
    {Z : SSet.{u + 2}} (p : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk p ⟶ ambientUniversalProjection.{u + 1})
    {d f₀ col₀ row₁ short : Δ[1] ⟶ Z}
    {s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v : ambientOppositeQuasicategories.{u + 1}}
    (hd : straighteningEdgeLabel p ambientLabel d = v)
    {N : SmallQuasicategory.{u + 1}} (hv : v = op N)
    (hvert : VerticalClass p m f₀ col₀ short s₀)
    (hf : straighteningEdgeLabel p ambientLabel short = v)
    (hx : op (ambientOppositeEdgeSource (col₀ ≫ p)) = v)
    (hy : op (ambientOppositeEdgeTarget (col₀ ≫ p)) =
      straighteningEdgeLabel p ambientLabel row₁)
    (path : Δ[1] ⟶ ambientPresheaf.{u + 1}.value v)
    (diag : DiagonalEquation (mixedEdge p m short hf)
      ((mixedEdge p m row₁ rfl).map (rightFunctor (col₀ ≫ p) hx hy))
      (homMk (mixedEdge p m d hd)) path)
    {T C A B : HomotopyCategory N.1} (leg : T ⟶ C) (φ : A ⟶ B)
    (ht : (joinedValueDownFunctor hv).obj (.mk (mixedEdgeTgt p m d hd)) = T)
    (hb : (joinedValueDownFunctor hv).obj (.mk
      ((rightFunctor (col₀ ≫ p) hx hy).app (op ⦋0⦌) (mixedEdgeTgt p m row₁ rfl))) = C)
    (top : ∀ e : Edge (mixedEdgeTgt p m d hd)
        ((rightFunctor (col₀ ≫ p) hx hy).app (op ⦋0⦌) (mixedEdgeTgt p m row₁ rfl)),
      SSet.yonedaEquiv.symm e.edge = path →
      (joinedValueDownFunctor hv).map (homMk e) ≫ eqToHom hb = eqToHom ht ≫ leg) :
    PointedSplitAcrossCoordinates p m d hd hv ht leg f₀ col₀ row₁ s₀ φ := by
  have h := (verticalClass_label_eq p m f₀ col₀ short s₀ hvert).symm.trans hf
  obtain ⟨hf₀, hg₀, hl, hs, he, hm, eq⟩ :=
    verticalClass_at p m f₀ col₀ short s₀ h hvert
  let l := mixedEdge p m short hl
  let u := transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀
  let j := mixedEdge p m col₀ hg₀
  let r := (mixedEdge p m row₁ rfl).map (rightFunctor (col₀ ≫ p) hx hy)
  let δ := mixedEdge p m d hd
  have diag' := diagonalEquation_congr_first_proof p m hf hl diag
  exact ⟨h, hf₀, hg₀, hx, hy,
    ⟨path, splitDiagonalEquation l (u.map (eqToHom (congrArg ambientPresheaf.value h))) j r
      (homMk δ) path diag' hs he hm eq⟩,
    acrossReading_of_diagonal ambientPresheaf.{u + 1}.value
      (c := op N) (fun _ h' ↦ joinedValueDownFunctor h')
      h hv δ l u j r path diag' hs he hm eq ht hb leg top φ⟩

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
/-- Combine `PointedDiagonalLegAtReadPoint` with `CellVertical.VerticalClass` on `t_across` to
deliver `PointedSplitAcrossCoordinates` at the same `readPoint`. -/
private theorem PointedDiagonalLegAtReadPoint.splitAcrossCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    {t_across : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ f₀ col₀ row₁ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {s₀ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y_across z : Tops.{u} _⦋0⦌} {r_across : Edge x y_across} {e_across : Edge y_across z}
    {r' : Edge x z} {c_across : Edge.CompStruct r_across e_across r'}
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z}
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {hcorner : s_corner ≫ qχ = x_node}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)}
    (hAt : PointedDiagonalLegAtReadPoint qχ m t_across d₀ hv₀ c_across
      s_corner x_node hcorner hv hnode)
    (hvert : VerticalClass qχ m f₀ col₀ (SSet.stdSimplex.δ (2 : Fin 3) ≫ t_across) s₀)
    (h_across0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ t_across = row₁)
    (hgp : (SSet.stdSimplex.δ (2 : Fin 3) ≫ t_across) ≫ qχ = col₀ ≫ qχ)
    {A₀ B₀ : HomotopyCategory (catInfinity.vertexEquiv z.1).1} (φ : A₀ ⟶ B₀) :
    let F := joinedValueDownFunctor hv
    let p_corner := SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)
    let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner)
    ∃ (ht' : F.obj (HomotopyCategory.mk (mixedEdgeTgt qχ m d₀ hv₀)) =
        (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀)),
      PointedSplitAcrossCoordinates qχ m d₀ hv₀ hv ht'
        ((legIso c_across).inv.app (.mk x₀)) f₀ col₀ row₁ s₀ φ := by
  subst row₁
  intro F p_corner x₀
  obtain ⟨_, _, _, hf, hx, hy, _, _, _, _, hDiag₀, hTop⟩ := hAt
  obtain ⟨hx_col, hy_col, hDiag₂⟩ := diagonalEquation_congr_base hgp hx hy hDiag₀
  have hd := hDiag₂
  unfold DiagonalEquation at hd
  obtain ⟨_, _, d, hd, _⟩ := hd
  obtain ⟨ht, hb, _⟩ := (hTop d hd).map_cancel
  refine ⟨ht, PointedSplitAcrossCoordinates.of_vertical qχ m hv₀ hv hvert hf
    hx_col hy_col _ hDiag₂ _ φ ht hb ?_⟩
  intro d' hd'
  obtain ⟨_, _, h⟩ := (hTop d' hd').map_cancel
  exact h

attribute [local irreducible] PointedDiagonalLeg PointedDiagonalLegAtReadPoint
  PairedPointedFaceCoordinates PointedNamedDownFaceCoordinates PointedSplitAcrossCoordinates

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
/-- The existing paired coordinates and their split version at the very same point.
The latter use one diagonal and one target equality for both inverse legs. -/
private def PairedPointedSplitFaceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    (t_down t_across : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ f₀ col₀ row₁ row₀ col₁ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    (s₀ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    {x y_down y_across z : Tops.{u} _⦋0⦌}
    {r_down : Edge x y_down} {e_down : Edge y_down z}
    {r_across : Edge x y_across} {e_across : Edge y_across z}
    {r' : Edge x z}
    (c_down : Edge.CompStruct r_down e_down r')
    (c_across : Edge.CompStruct r_across e_across r')
    {v_node : ambientOppositeQuasicategories.{u + 1}}
    (hv : v₀ = op (catInfinity.vertexEquiv z.1))
    (hnode : v_node = op (catInfinity.vertexEquiv x.1))
    (p_corner : (ambientPresheaf.{u + 1}.value v_node) _⦋0⦌)
    {A B : HomotopyCategory (catInfinity.vertexEquiv z.1).1} (φ : A ⟶ B) : Prop :=
  let F := joinedValueDownFunctor hv
  let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
    ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner)
  PairedPointedFaceCoordinates qχ m t_down t_across d₀ hv₀ c_down c_across hv hnode p_corner ∧
  ∃ (ht' : F.obj (HomotopyCategory.mk (mixedEdgeTgt qχ m d₀ hv₀)) =
        (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀)),
    PointedNamedDownFaceCoordinates qχ m d₀ hv₀ hv ht'
      ((legIso c_down).inv.app (.mk x₀)) row₀ col₁ ∧
    PointedSplitAcrossCoordinates qχ m d₀ hv₀ hv ht'
      ((legIso c_across).inv.app (.mk x₀)) f₀ col₀ row₁ s₀ φ

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
private theorem PointedDiagonalLegAtReadPoint.pairedSplitFaceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    {t_down t_across : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ f₀ col₀ row₁ row₀ col₁ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {s₀ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y_down y_across z : Tops.{u} _⦋0⦌}
    {r_down : Edge x y_down} {e_down : Edge y_down z}
    {r_across : Edge x y_across} {e_across : Edge y_across z}
    {r' : Edge x z}
    {c_down : Edge.CompStruct r_down e_down r'}
    {c_across : Edge.CompStruct r_across e_across r'}
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z}
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {hcorner : s_corner ≫ qχ = x_node}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)}
    (hDown : PointedDiagonalLegAtReadPoint qχ m t_down d₀ hv₀ c_down
      s_corner x_node hcorner hv hnode)
    (hAcross : PointedDiagonalLegAtReadPoint qχ m t_across d₀ hv₀ c_across
      s_corner x_node hcorner hv hnode)
    (hvert : VerticalClass qχ m f₀ col₀ (SSet.stdSimplex.δ (2 : Fin 3) ≫ t_across) s₀)
    (h_down2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ t_down = row₀)
    (h_down0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ t_down = col₁)
    (h_across0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ t_across = row₁)
    (hgp : (SSet.stdSimplex.δ (2 : Fin 3) ≫ t_across) ≫ qχ = col₀ ≫ qχ)
    {A B : HomotopyCategory (catInfinity.vertexEquiv z.1).1} (φ : A ⟶ B) :
    PairedPointedSplitFaceCoordinates qχ m t_down t_across d₀ f₀ col₀ row₁ row₀ col₁ s₀ hv₀
      c_down c_across hv hnode (SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)) φ := by
  obtain ⟨htNamed, hNamedD⟩ := hDown.namedDownFaceCoordinates qχ m h_down2 h_down0
  obtain ⟨htA, hSplitA⟩ := hAcross.splitAcrossCoordinates qχ m hvert h_across0 hgp φ
  exact ⟨PointedDiagonalLegAtReadPoint.pairedFaceCoordinates qχ m hDown hAcross,
    htA, hNamedD, hSplitA⟩

attribute [local irreducible] PairedPointedSplitFaceCoordinates ShiftPointedFaceCoordinates

/-- The two original triangles, with the common diagonal read at the final corner of L. -/
private def ShiftSplitAt
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    {A B : HomotopyCategory (catInfinity.vertexEquiv
      (lTopSqVertex (reverseShift (shiftOpSquare X e)) 1 1).1).1} (φ : A ⟶ B) : Prop :=
  let qχ := q ≫ inverseImages X
  let sq := reverseShift (shiftOpSquare X e)
  let s₀ := SSet.stdSimplex.δ (1 : Fin 2) ≫ column e 0 ≫ inverseImages X
  let t_across := lowerTriangle ≫ L
  let t_down := upperTriangle ≫ L
  let d₀ := SSet.stdSimplex.δ (1 : Fin 3) ≫ t_across
  let v₀ := straighteningEdgeLabel qχ ambientLabel d₀
  let s_corner := squareFinalCorner L
  let x_node := universalPoint (inverseImages X) (node e 1 1)
  let v_node := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv x_node)
  ∃ (hcorner : s_corner ≫ qχ = x_node)
    (hv : v₀ = op (catInfinity.vertexEquiv (lTopSqVertex sq 1 1).1))
    (hnode : v_node = op (catInfinity.vertexEquiv (lTopSqVertex sq 0 0).1)),
    PairedPointedSplitFaceCoordinates qχ m t_down t_across d₀ f₀ col₀ row₁ row₀ col₁ s₀ rfl
      (lTopSqDownComp sq) (lTopSqAcrossComp sq) hv hnode
      (SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)) φ

private theorem shiftSplitAt
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    {A B : HomotopyCategory (catInfinity.vertexEquiv
      (lTopSqVertex (reverseShift (shiftOpSquare X e)) 1 1).1).1} (φ : A ⟶ B)
    (hSq : L ≫ q = square e)
    (hvert : VerticalClass (q ≫ inverseImages X) m f₀ col₀
      (SSet.stdSimplex.δ (2 : Fin 3) ≫ lowerTriangle ≫ L)
      (SSet.stdSimplex.δ (1 : Fin 2) ≫ column e 0 ≫ inverseImages X))
    (h_down2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L = row₀)
    (h_down0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ upperTriangle ≫ L = col₁)
    (h_across0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ lowerTriangle ≫ L = row₁)
    (hgp : (SSet.stdSimplex.δ (2 : Fin 3) ≫ lowerTriangle ≫ L) ≫ q ≫ inverseImages X =
      col₀ ≫ q ≫ inverseImages X) :
    ShiftSplitAt X q e m L f₀ col₀ row₁ row₀ col₁ φ := by
  let qχ := q ≫ inverseImages X
  obtain ⟨_, _, _, hcorner, _, _, hv, hnode, _, _, hAtAcross, hAtDown⟩ :=
    shiftPointedLegs X q e m L hSq
  exact ⟨hcorner, hv, hnode,
    PointedDiagonalLegAtReadPoint.pairedSplitFaceCoordinates qχ m hAtDown hAtAcross hvert
      h_down2 h_down0 h_across0 hgp φ⟩

attribute [local irreducible] ShiftSplitAt VerticalClass

/-- Read the specified component by any corner functor D. The two endpoint
identifications and the equation for D.map are the inputs of AcrossReading. -/
private def ReadShiftComponent
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    {K : SSet.{u + 2}} {A B : HomotopyCategory K} (component : A ⟶ B) : Prop :=
  let sq := reverseShift (shiftOpSquare X e)
  ∀ D : HomotopyCategory K ⥤ HomotopyCategory (catInfinity.vertexEquiv (lTopSqVertex sq 1 1).1).1,
    ShiftSplitAt X q e m L f₀ col₀ row₁ row₀ col₁ (D.map component)

attribute [local irreducible] ReadShiftComponent transportCell

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {M' M Z : SSet.{u + 2}}
    (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P f i,
      mapHomotopyCategory (correspondenceFiberMap P f i) ⊣ mapHomotopyCategory G)
    (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (s_top : M' ⟶ Z) (t_bot : M ⟶ Z)
    (J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber f 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z)

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
/-- For the fixed component at y, retain the representatives of w and the two
given columns before choosing D. Its image of w.app y is the first factor
in the across reading. No change of the square or classifier is made. -/
private def ShiftLiftedPointedSplit : Prop :=
  let x := (a 1).1.app (op ⦋0⦌) y
  let z := r.app (op ⦋0⦌) y
  let i₀ := inc (P ≫ f) 0 ≫ s_top
  let k₀ := inc f 0 ≫ t_bot
  let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
  let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f) hr'.choose x).map s_top).edge
  let row₁ := SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t_bot).edge
  ∃ (u : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z))
    (j : Edge (i₀.app (op ⦋0⦌) ((a 0).1.app (op ⦋0⦌) z)) (k₀.app (op ⦋0⦌) z))
    (j' : Edge ((inc (P ≫ f) 1 ≫ s_top).app (op ⦋0⦌) x) ((inc f 1 ≫ t_bot).app (op ⦋0⦌) y)),
    let f₀ := SSet.yonedaEquiv.symm (u.map i₀).edge
    let col₀ := SSet.yonedaEquiv.symm j.edge
    let col₁ := SSet.yonedaEquiv.symm j'.edge
    homMk u = w.app (HomotopyCategory.mk y) ∧
    col₀ = intervalEdge z ≫ J 0 ∧
    col₁ = intervalEdge y ≫ J 1 ∧
    col₀ ≫ q = column e 0 ∧
    IsCartesianEdge q col₀ ∧
    IsCartesianEdge q col₁ ∧
    ReadShiftComponent X q e m L f₀ col₀ row₁ row₀ col₁ (w.app (.mk y))

/-- Split the upper (across) face in `shiftPointedFaceCoordinates` for an actual `LiftedComponent`
and its given `y` using `LiftedSides.liftedComponentSides` and `CellVertical.VerticalClass`. -/
private theorem shiftLiftedPointedSplit
    (hSq : L ≫ q = square e)
    (hL : LiftedComponent P f hf hf' hr hr' a q e s_top t_bot J y L) :
    ShiftPointedFaceCoordinates X q e m L ∧
      ShiftLiftedPointedSplit X P f hf hf' hr hr' a q e m s_top t_bot J y L := by
  obtain ⟨u, j, j', hu, ej, ej', hcol, cj, cj', _, hvert, _⟩ :=
    liftedComponentSides P f hf hf' hr hr' a q e (inverseImages X) m s_top t_bot J y L hL
  obtain ⟨u₀, j₀, l₀, T, j₁, ej₀, ej₁, _, hT, _, _, hl, hr₁, hup, hb⟩ := hL
  obtain ⟨_, hgp⟩ := liftedColumnZeroBase q e (inverseImages X) L
    (u₀.map (inc (P ≫ f) 0 ≫ s_top)) j₀ l₀ T (SSet.yonedaEquiv.symm j.edge)
    (ej.trans ej₀.symm) hT hup
  refine ⟨shiftPointedFaceCoordinates X q e m L hSq, u, j, j', hu, ej, ej',
    hcol, cj, cj', ?_⟩
  unfold ReadShiftComponent
  intro sq D
  exact shiftSplitAt X q e m L _ _ _ _ _ (D.map ((transportCell P f hf hf' hr hr'
    (a 0).2 (a 1).2).app (.mk y))) hSq hvert
    ((upperTriangle_two_comp L).trans hl)
    (((upperTriangle_zero_comp L).trans hb).trans (ej₁.trans ej'.symm))
    ((lowerTriangle_zero_comp L).trans hr₁) hgp

end

end

/-- On the walking arrow the diagonal and its first factor have distinct endpoints. -/
example :
    let d := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    let F := 𝟭 (HomotopyCategory (Δ[1] : SSet.{0}))
    edgeSrc d ≠ edgeTgt d ∧
      SplitFaceCoordinates F d rfl rfl (homMk d) (𝟙 _) ∧
      FaceCoordinates F d rfl rfl (homMk d) (𝟙 _) := by
  intro d F
  let j := Edge.id (edgeTgt d)
  have ht := stdSimplex.δ_comp_yonedaEquiv_symm d.edge (0 : Fin 2)
  have hs := stdSimplex.δ_comp_yonedaEquiv_symm d.edge (1 : Fin 2)
  have he : d.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := rfl
  rw [d.tgt_eq, he, Equiv.symm_apply_apply, Category.comp_id] at ht
  rw [d.src_eq, he, Equiv.symm_apply_apply, Category.comp_id] at hs
  refine ⟨fun h ↦ stdSimplex_δ_zero_ne_δ_one
    (ht.trans ((congrArg SSet.yonedaEquiv.symm h.symm).trans hs.symm)), ?_⟩
  refine splitAndFaceCoordinates_of_verticalTop F d d d j j (SSet.const (edgeTgt d))
    ⟨rfl, rfl, j, yonedaEquiv_symm_id_edge _, by rw [edge_ofEq_rfl, edge_ofEq_rfl]⟩
    rfl rfl rfl ?_ rfl rfl rfl rfl rfl _ _ ?_ ?_
  · simp only [edge_ofEq_rfl, j, HomotopyCategory.homMk_id, Category.comp_id]
  · intro e h
    have eq : e = j := Edge.ext (SSet.yonedaEquiv.symm.injective
      (h.trans (yonedaEquiv_symm_id_edge _).symm))
    simp [eq, j]
  · simp [edge_ofEq_rfl, j, F]

end

end HigherToposTheory.ShiftSection
