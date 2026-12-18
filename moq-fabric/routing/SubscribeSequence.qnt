module SubscribeSequence {
  pure val Modulus = 65536
  pure val HalfRange = Modulus / 2

  pure def Newer(received: int, stored: int): bool = {
    val distance = (received - stored + Modulus) % Modulus
    distance > 0 and distance < HalfRange
  }
}
